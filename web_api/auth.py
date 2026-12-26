"""Google Identity Services authentication & HMAC-SHA256 session cookies for Proof-Harness."""

from __future__ import annotations

import base64
from dataclasses import dataclass
import hashlib
import hmac
import json
import os
import secrets
import time
from typing import Any, Callable, Dict, Optional, Set
import urllib.error
import urllib.parse
import urllib.request

from fastapi import HTTPException, Request, Response

SESSION_COOKIE_NAME = "ph_session"
SESSION_TTL_SECONDS = 7 * 24 * 3600  # 7 days
GOOGLE_TOKENINFO_URL = "https://oauth2.googleapis.com/tokeninfo"
VALID_GOOGLE_ISSUERS = {"accounts.google.com", "https://accounts.google.com"}


def user_dir_id_for_sub(sub: str) -> str:
    """Returns a deterministic, filesystem-safe 16-hex directory id for a user `sub`."""
    return hashlib.sha256(sub.encode("utf-8")).hexdigest()[:16]


@dataclass(frozen=True)
class AuthenticatedUser:
    """Authenticated user identity derived from Google ID token or local dev bypass."""

    sub: str
    email: str
    name: str
    picture: str = ""
    is_admin: bool = False

    @property
    def user_dir_id(self) -> str:
        return user_dir_id_for_sub(self.sub)

    def to_public_dict(self) -> Dict[str, Any]:
        return {
            "sub": self.sub,
            "email": self.email,
            "name": self.name,
            "picture": self.picture,
            "user_dir_id": self.user_dir_id,
            "is_admin": self.is_admin,
        }


def _b64url_encode(data: bytes) -> str:
    return base64.urlsafe_b64encode(data).rstrip(b"=").decode("ascii")


def _b64url_decode(text: str) -> bytes:
    pad = "=" * ((4 - len(text) % 4) % 4)
    return base64.urlsafe_b64decode(text + pad)


def default_verify_google_id_token(
    credential: str,
    expected_client_id: str,
    *,
    timeout: float = 10.0,
) -> Dict[str, Any]:
    """Verifies a Google ID token via Google's `tokeninfo` endpoint."""
    token = (credential or "").strip()
    if not token:
        raise ValueError("Missing Google credential token.")
    if not expected_client_id:
        raise ValueError("GOOGLE_CLIENT_ID is not configured on the server.")

    url = f"{GOOGLE_TOKENINFO_URL}?{urllib.parse.urlencode({'id_token': token})}"
    req = urllib.request.Request(url, method="GET")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            if resp.status != 200:
                raise ValueError(f"Google tokeninfo returned HTTP {resp.status}")
            payload = json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        raise ValueError(f"Invalid Google ID token (HTTP {exc.code}).") from exc
    except (urllib.error.URLError, TimeoutError, OSError, ValueError) as exc:
        raise ValueError(f"Failed to verify Google ID token: {exc}") from exc

    if not isinstance(payload, dict):
        raise ValueError("Unexpected Google tokeninfo payload.")

    aud = str(payload.get("aud") or "")
    if aud != expected_client_id:
        raise ValueError("Google ID token audience mismatch.")

    iss = str(payload.get("iss") or "")
    if iss and iss not in VALID_GOOGLE_ISSUERS:
        raise ValueError("Invalid Google ID token issuer.")

    exp_raw = payload.get("exp")
    try:
        exp = int(exp_raw)
    except (TypeError, ValueError) as exc:
        raise ValueError("Google ID token missing valid expiration.") from exc
    if exp <= int(time.time()):
        raise ValueError("Google ID token has expired.")

    sub = str(payload.get("sub") or "").strip()
    if not sub:
        raise ValueError("Google ID token missing subject (`sub`).")

    return {
        "sub": sub,
        "email": str(payload.get("email") or ""),
        "name": str(payload.get("name") or payload.get("email") or "User"),
        "picture": str(payload.get("picture") or ""),
    }


GoogleTokenVerifier = Callable[[str, str], Dict[str, Any]]


def _parse_bool_env(name: str, default: bool = False) -> bool:
    raw = os.environ.get(name)
    if raw is None:
        return default
    return raw.strip().lower() in ("1", "true", "yes", "on")


def _parse_admin_emails(raw: Optional[str] = None) -> Set[str]:
    val = raw if raw is not None else os.environ.get("PROOF_HARNESS_ADMIN_EMAILS", "")
    return {e.strip().lower() for e in val.split(",") if e.strip()}


class AuthManager:
    """Manages Google ID token verification and HMAC-SHA256 signed session cookies."""

    def __init__(
        self,
        *,
        google_client_id: Optional[str] = None,
        disable_auth: Optional[bool] = None,
        session_secret: Optional[str] = None,
        token_verifier: Optional[GoogleTokenVerifier] = None,
        admin_emails: Optional[Set[str]] = None,
        cookie_secure: Optional[bool] = None,
    ) -> None:
        self.google_client_id = (
            google_client_id
            if google_client_id is not None
            else os.environ.get("GOOGLE_CLIENT_ID", "").strip()
        )
        self.disable_auth = (
            disable_auth
            if disable_auth is not None
            else _parse_bool_env("DISABLE_AUTH", default=False)
        )
        secret = (
            session_secret
            if session_secret is not None
            else os.environ.get("PROOF_HARNESS_SESSION_SECRET", "").strip()
        )
        if not secret:
            secret = secrets.token_hex(32)
        self._secret_bytes = secret.encode("utf-8")
        self._verify_token: GoogleTokenVerifier = token_verifier or default_verify_google_id_token
        self.admin_emails: Set[str] = (
            {e.lower() for e in admin_emails}
            if admin_emails is not None
            else _parse_admin_emails()
        )
        self.cookie_secure = (
            cookie_secure
            if cookie_secure is not None
            else _parse_bool_env("PROOF_HARNESS_SECURE_COOKIE", default=False)
        )

    @property
    def auth_required(self) -> bool:
        return not self.disable_auth

    def dev_user(self) -> AuthenticatedUser:
        return AuthenticatedUser(
            sub="local-dev-user",
            email="dev@localhost",
            name="Local Developer",
            picture="",
            is_admin=True,
        )

    def _sign_payload(self, payload_b64: str) -> str:
        return hmac.new(
            self._secret_bytes,
            payload_b64.encode("ascii"),
            hashlib.sha256,
        ).hexdigest()

    def create_session_token(self, user: AuthenticatedUser, ttl_seconds: int = SESSION_TTL_SECONDS) -> str:
        now = int(time.time())
        payload = {
            "sub": user.sub,
            "email": user.email,
            "name": user.name,
            "picture": user.picture,
            "iat": now,
            "exp": now + ttl_seconds,
        }
        payload_b64 = _b64url_encode(json.dumps(payload, separators=(",", ":")).encode("utf-8"))
        sig = self._sign_payload(payload_b64)
        return f"{payload_b64}.{sig}"

    def parse_session_token(self, token: Optional[str]) -> Optional[AuthenticatedUser]:
        if not token or "." not in token:
            return None
        parts = token.split(".", 1)
        if len(parts) != 2:
            return None
        payload_b64, sig = parts
        expected_sig = self._sign_payload(payload_b64)
        if not hmac.compare_digest(sig, expected_sig):
            return None
        try:
            data = json.loads(_b64url_decode(payload_b64).decode("utf-8"))
        except Exception:
            return None
        if not isinstance(data, dict):
            return None
        exp = data.get("exp")
        if not isinstance(exp, int) or exp <= int(time.time()):
            return None
        sub = str(data.get("sub") or "").strip()
        if not sub:
            return None
        email = str(data.get("email") or "")
        return AuthenticatedUser(
            sub=sub,
            email=email,
            name=str(data.get("name") or email or "User"),
            picture=str(data.get("picture") or ""),
            is_admin=email.lower() in self.admin_emails,
        )

    def authenticate_google_credential(self, credential: str) -> AuthenticatedUser:
        claims = self._verify_token(credential, self.google_client_id)
        sub = str(claims.get("sub") or "").strip()
        if not sub:
            raise ValueError("Verified Google token missing subject (`sub`).")
        email = str(claims.get("email") or "")
        return AuthenticatedUser(
            sub=sub,
            email=email,
            name=str(claims.get("name") or email or "User"),
            picture=str(claims.get("picture") or ""),
            is_admin=email.lower() in self.admin_emails,
        )

    def set_session_cookie(self, response: Response, user: AuthenticatedUser) -> str:
        token = self.create_session_token(user)
        response.set_cookie(
            key=SESSION_COOKIE_NAME,
            value=token,
            max_age=SESSION_TTL_SECONDS,
            httponly=True,
            samesite="lax",
            secure=self.cookie_secure,
            path="/",
        )
        return token

    def clear_session_cookie(self, response: Response) -> None:
        response.delete_cookie(
            key=SESSION_COOKIE_NAME,
            httponly=True,
            samesite="lax",
            secure=self.cookie_secure,
            path="/",
        )

    def get_current_user(self, request: Request) -> Optional[AuthenticatedUser]:
        cookie_val = request.cookies.get(SESSION_COOKIE_NAME)
        user = self.parse_session_token(cookie_val)
        if user is not None:
            return user
        if self.disable_auth:
            return self.dev_user()
        return None

    def require_user(self, request: Request) -> AuthenticatedUser:
        user = self.get_current_user(request)
        if user is None:
            raise HTTPException(status_code=401, detail="Authentication required. Please sign in with Google.")
        return user
