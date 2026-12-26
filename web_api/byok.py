"""Per-user BYOK (Bring Your Own Key) tier preset storage backed by SQLite + optional encryption."""

from __future__ import annotations

import base64
import copy
import hashlib
import hmac
import os
import secrets
from typing import Any, Dict, Optional

from web_api.db import ProofHarnessDB

TIERS = ("low", "medium", "high")
ROLES = ("prover", "synthesizer", "auditor")

DEFAULT_TIER_PRESETS: Dict[str, Dict[str, Dict[str, str]]] = {
    "low": {
        "prover": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o-mini",
            "api_key": "",
        },
        "synthesizer": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o-mini",
            "api_key": "",
        },
        "auditor": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o-mini",
            "api_key": "",
        },
    },
    "medium": {
        "prover": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o",
            "api_key": "",
        },
        "synthesizer": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o-mini",
            "api_key": "",
        },
        "auditor": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o",
            "api_key": "",
        },
    },
    "high": {
        "prover": {
            "base_url": "https://api.openai.com/v1",
            "model": "o3-mini",
            "api_key": "",
        },
        "synthesizer": {
            "base_url": "https://api.openai.com/v1",
            "model": "gpt-4o",
            "api_key": "",
        },
        "auditor": {
            "base_url": "https://api.openai.com/v1",
            "model": "o3",
            "api_key": "",
        },
    },
}

_ENC_PREFIX = "enc:v1:"


def mask_api_key(api_key: str) -> str:
    """Produces a non-sensitive hint like `sk-...xxxx` without exposing the secret."""
    key = (api_key or "").strip()
    if not key:
        return ""
    if len(key) >= 8:
        return f"{key[:3]}...{key[-4:]}"
    if len(key) >= 4:
        return f"***{key[-2:]}"
    return "***"


def _derive_keys(secret: str) -> tuple[bytes, bytes]:
    enc_key = hashlib.sha256(f"enc:{secret}".encode("utf-8")).digest()
    mac_key = hashlib.sha256(f"mac:{secret}".encode("utf-8")).digest()
    return enc_key, mac_key


def _keystream(enc_key: bytes, nonce: bytes, length: int) -> bytes:
    out = bytearray()
    counter = 0
    while len(out) < length:
        block = hashlib.sha256(enc_key + nonce + counter.to_bytes(4, "big")).digest()
        out.extend(block)
        counter += 1
    return bytes(out[:length])


def _encrypt_secret(plaintext: str, key_secret: str) -> str:
    if not plaintext or not key_secret:
        return plaintext
    enc_key, mac_key = _derive_keys(key_secret)
    nonce = secrets.token_bytes(16)
    pt_bytes = plaintext.encode("utf-8")
    ks = _keystream(enc_key, nonce, len(pt_bytes))
    ct = bytes(a ^ b for a, b in zip(pt_bytes, ks))
    mac = hmac.new(mac_key, nonce + ct, hashlib.sha256).hexdigest()
    nonce_b64 = base64.urlsafe_b64encode(nonce).decode("ascii")
    ct_b64 = base64.urlsafe_b64encode(ct).decode("ascii")
    return f"{_ENC_PREFIX}{nonce_b64}:{ct_b64}:{mac}"


def _decrypt_secret(stored: str, key_secret: str) -> str:
    if not stored:
        return ""
    if not stored.startswith(_ENC_PREFIX):
        return stored
    if not key_secret:
        return ""
    body = stored[len(_ENC_PREFIX):]
    parts = body.split(":")
    if len(parts) != 3:
        return ""
    nonce_b64, ct_b64, mac = parts
    try:
        nonce = base64.urlsafe_b64decode(nonce_b64.encode("ascii"))
        ct = base64.urlsafe_b64decode(ct_b64.encode("ascii"))
    except Exception:
        return ""
    enc_key, mac_key = _derive_keys(key_secret)
    expected_mac = hmac.new(mac_key, nonce + ct, hashlib.sha256).hexdigest()
    if not hmac.compare_digest(mac, expected_mac):
        return ""
    ks = _keystream(enc_key, nonce, len(ct))
    pt = bytes(a ^ b for a, b in zip(ct, ks))
    return pt.decode("utf-8", errors="replace")


class UserKeyStore:
    """Stores per-user BYOK tier configs (`low`/`medium`/`high`) in SQLite (`user_tier_keys`)."""

    def __init__(
        self,
        db: Optional[ProofHarnessDB] = None,
        key_secret: Optional[str] = None,
    ) -> None:
        self.db = db or ProofHarnessDB()
        self.key_secret = (
            key_secret
            if key_secret is not None
            else os.environ.get("PROOF_HARNESS_KEY_SECRET", "").strip()
        )

    def load_decrypted(self, user_sub: str) -> Dict[str, Dict[str, Dict[str, str]]]:
        """Loads decrypted tier configs for internal use only (NEVER return directly over HTTP)."""
        result = copy.deepcopy(DEFAULT_TIER_PRESETS)
        rows = self.db.list_user_tier_keys(user_sub)
        for row in rows:
            tier = str(row.get("tier") or "")
            role = str(row.get("role") or "")
            if tier not in TIERS or role not in ROLES:
                continue
            if row.get("base_url") is not None:
                result[tier][role]["base_url"] = str(row["base_url"]).strip()
            if row.get("model") is not None:
                result[tier][role]["model"] = str(row["model"]).strip()
            enc_val = str(row.get("encrypted_api_key") or "")
            result[tier][role]["api_key"] = _decrypt_secret(enc_val, self.key_secret) if enc_val else ""
        return result

    def save_updates(
        self,
        user_sub: str,
        updates: Dict[str, Any],
    ) -> Dict[str, Any]:
        """Merges partial/full tier updates into SQLite `user_tier_keys` and returns masked view."""
        current = self.load_decrypted(user_sub)
        tiers_in = updates.get("tiers", updates) if isinstance(updates, dict) else {}
        if not isinstance(tiers_in, dict):
            raise ValueError("Invalid BYOK payload: expected mapping of tiers.")

        for tier in TIERS:
            t_in = tiers_in.get(tier)
            if not isinstance(t_in, dict):
                continue
            for role in ROLES:
                r_in = t_in.get(role)
                if not isinstance(r_in, dict):
                    continue
                if r_in.get("base_url") is not None:
                    current[tier][role]["base_url"] = str(r_in["base_url"]).strip()
                if r_in.get("model") is not None:
                    current[tier][role]["model"] = str(r_in["model"]).strip()
                if r_in.get("clear_key") is True:
                    current[tier][role]["api_key"] = ""
                elif "api_key" in r_in and r_in["api_key"] is not None:
                    new_key = str(r_in["api_key"]).strip()
                    if new_key:
                        current[tier][role]["api_key"] = new_key

                entry = current[tier][role]
                raw_key = entry["api_key"]
                enc_key = _encrypt_secret(raw_key, self.key_secret) if raw_key else ""
                hint = mask_api_key(raw_key)
                self.db.upsert_user_tier_key(
                    user_sub=user_sub,
                    tier=tier,
                    role=role,
                    base_url=entry["base_url"],
                    model=entry["model"],
                    encrypted_api_key=enc_key,
                    key_hint=hint,
                )

        return self.get_masked(user_sub)

    def get_masked(self, user_sub: str) -> Dict[str, Any]:
        """Returns masked BYOK config (NEVER exposes raw API keys)."""
        dec = self.load_decrypted(user_sub)
        masked_tiers: Dict[str, Dict[str, Dict[str, Any]]] = {}
        for tier in TIERS:
            masked_tiers[tier] = {}
            for role in ROLES:
                entry = dec[tier][role]
                key = entry.get("api_key", "")
                masked_tiers[tier][role] = {
                    "base_url": entry.get("base_url", ""),
                    "model": entry.get("model", ""),
                    "has_key": bool(key),
                    "key_hint": mask_api_key(key),
                }
        return {
            "encrypted_at_rest": bool(self.key_secret),
            "tiers": masked_tiers,
        }

    def get_tier_credentials(self, user_sub: str, tier: str) -> Dict[str, Dict[str, str]]:
        """Returns decrypted credentials for a single tier (`low`/`medium`/`high`)."""
        t = tier if tier in TIERS else "medium"
        return self.load_decrypted(user_sub)[t]
