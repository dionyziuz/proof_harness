#!/usr/bin/env python3
"""Send a proactive verified alert to @proofharness_bot (TELEGRAM_CHAT_ID from .env)."""

from __future__ import annotations

import html
import sys
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT))

from core_engine.telegram import load_telegram_credentials, send_telegram_message


def main() -> int:
    if len(sys.argv) < 2:
        print("Usage: notify_telegram.py <message>", file=sys.stderr)
        return 2
    msg = " ".join(sys.argv[1:]).strip()
    token, chat_id = load_telegram_credentials(PROJECT_ROOT / ".env")
    ok = send_telegram_message(token, chat_id, html.escape(msg))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
