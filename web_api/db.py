"""ACID SQLite persistence (WAL mode) for Proof-Harness users, BYOK tier keys, and campaigns."""

from __future__ import annotations

from contextlib import contextmanager
from datetime import datetime, timezone
import os
from pathlib import Path
import sqlite3
import threading
from typing import Any, Dict, Iterator, List, Optional

PROJECT_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_DB_PATH = Path(
    os.environ.get(
        "PROOF_HARNESS_DB_PATH",
        str(PROJECT_ROOT / "data" / "web_workspaces" / "proof_harness.db"),
    )
)


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


SCHEMA_SQL = """
CREATE TABLE IF NOT EXISTS users (
    sub TEXT PRIMARY KEY,
    email TEXT,
    name TEXT,
    picture TEXT,
    is_admin INTEGER DEFAULT 0,
    created_at TEXT,
    last_login_at TEXT
);

CREATE TABLE IF NOT EXISTS user_tier_keys (
    user_sub TEXT,
    tier TEXT,
    role TEXT,
    base_url TEXT,
    model TEXT,
    encrypted_api_key TEXT,
    key_hint TEXT,
    updated_at TEXT,
    PRIMARY KEY (user_sub, tier, role)
);

CREATE TABLE IF NOT EXISTS campaigns (
    campaign_id TEXT,
    user_sub TEXT,
    name TEXT,
    tier TEXT,
    status TEXT,
    work_dir TEXT,
    created_at TEXT,
    updated_at TEXT,
    PRIMARY KEY (user_sub, campaign_id)
);
"""


class ProofHarnessDB:
    """Thread-safe SQLite (WAL mode) store for users, encrypted BYOK keys, and campaign ownership."""

    def __init__(self, db_path: Optional[Path] = None) -> None:
        self.db_path = Path(db_path or DEFAULT_DB_PATH).resolve()
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.RLock()
        self._init_db()

    def _connect(self) -> sqlite3.Connection:
        conn = sqlite3.connect(str(self.db_path), timeout=15.0, check_same_thread=False)
        conn.row_factory = sqlite3.Row
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        conn.execute("PRAGMA foreign_keys=ON;")
        conn.execute("PRAGMA busy_timeout=5000;")
        return conn

    @contextmanager
    def _tx(self) -> Iterator[sqlite3.Connection]:
        with self._lock:
            conn = self._connect()
            try:
                yield conn
                conn.commit()
            except Exception:
                conn.rollback()
                raise
            finally:
                conn.close()

    def _init_db(self) -> None:
        with self._tx() as conn:
            conn.executescript(SCHEMA_SQL)
        try:
            os.chmod(self.db_path, 0o600)
        except OSError:
            pass

    def journal_mode(self) -> str:
        with self._tx() as conn:
            row = conn.execute("PRAGMA journal_mode;").fetchone()
            return str(row[0]).lower() if row else ""

    # ------------------------------------------------------------------
    # Users
    # ------------------------------------------------------------------

    def upsert_user(
        self,
        *,
        sub: str,
        email: str,
        name: str,
        picture: str = "",
        is_admin: bool = False,
    ) -> Dict[str, Any]:
        now = _utc_now()
        with self._tx() as conn:
            conn.execute(
                """
                INSERT INTO users (sub, email, name, picture, is_admin, created_at, last_login_at)
                VALUES (?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(sub) DO UPDATE SET
                    email = excluded.email,
                    name = excluded.name,
                    picture = excluded.picture,
                    is_admin = excluded.is_admin,
                    last_login_at = excluded.last_login_at
                """,
                (sub, email, name, picture, 1 if is_admin else 0, now, now),
            )
            row = conn.execute("SELECT * FROM users WHERE sub = ?", (sub,)).fetchone()
            return dict(row) if row else {}

    def get_user(self, sub: str) -> Optional[Dict[str, Any]]:
        with self._tx() as conn:
            row = conn.execute("SELECT * FROM users WHERE sub = ?", (sub,)).fetchone()
            return dict(row) if row else None

    # ------------------------------------------------------------------
    # Per-User BYOK Tier Keys
    # ------------------------------------------------------------------

    def list_user_tier_keys(self, user_sub: str) -> List[Dict[str, Any]]:
        with self._tx() as conn:
            rows = conn.execute(
                """
                SELECT user_sub, tier, role, base_url, model, encrypted_api_key, key_hint, updated_at
                FROM user_tier_keys
                WHERE user_sub = ?
                """,
                (user_sub,),
            ).fetchall()
            return [dict(r) for r in rows]

    def upsert_user_tier_key(
        self,
        *,
        user_sub: str,
        tier: str,
        role: str,
        base_url: str,
        model: str,
        encrypted_api_key: str,
        key_hint: str,
    ) -> None:
        now = _utc_now()
        with self._tx() as conn:
            conn.execute(
                """
                INSERT INTO user_tier_keys
                    (user_sub, tier, role, base_url, model, encrypted_api_key, key_hint, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(user_sub, tier, role) DO UPDATE SET
                    base_url = excluded.base_url,
                    model = excluded.model,
                    encrypted_api_key = excluded.encrypted_api_key,
                    key_hint = excluded.key_hint,
                    updated_at = excluded.updated_at
                """,
                (user_sub, tier, role, base_url, model, encrypted_api_key, key_hint, now),
            )

    # ------------------------------------------------------------------
    # Campaign Ownership Registry
    # ------------------------------------------------------------------

    def upsert_campaign(
        self,
        *,
        user_sub: str,
        campaign_id: str,
        name: str,
        tier: str,
        status: str,
        work_dir: str,
    ) -> Dict[str, Any]:
        now = _utc_now()
        with self._tx() as conn:
            conn.execute(
                """
                INSERT INTO campaigns
                    (campaign_id, user_sub, name, tier, status, work_dir, created_at, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(user_sub, campaign_id) DO UPDATE SET
                    name = excluded.name,
                    tier = excluded.tier,
                    status = excluded.status,
                    work_dir = excluded.work_dir,
                    updated_at = excluded.updated_at
                """,
                (campaign_id, user_sub, name, tier, status, work_dir, now, now),
            )
            row = conn.execute(
                "SELECT * FROM campaigns WHERE user_sub = ? AND campaign_id = ?",
                (user_sub, campaign_id),
            ).fetchone()
            return dict(row) if row else {}

    def get_campaign(self, user_sub: str, campaign_id: str) -> Optional[Dict[str, Any]]:
        with self._tx() as conn:
            row = conn.execute(
                "SELECT * FROM campaigns WHERE user_sub = ? AND campaign_id = ?",
                (user_sub, campaign_id),
            ).fetchone()
            return dict(row) if row else None

    def list_campaigns(self, user_sub: str) -> List[Dict[str, Any]]:
        with self._tx() as conn:
            rows = conn.execute(
                "SELECT * FROM campaigns WHERE user_sub = ? ORDER BY created_at DESC",
                (user_sub,),
            ).fetchall()
            return [dict(r) for r in rows]

    def update_campaign_status(self, user_sub: str, campaign_id: str, status: str) -> None:
        now = _utc_now()
        with self._tx() as conn:
            conn.execute(
                """
                UPDATE campaigns
                SET status = ?, updated_at = ?
                WHERE user_sub = ? AND campaign_id = ?
                """,
                (status, now, user_sub, campaign_id),
            )
