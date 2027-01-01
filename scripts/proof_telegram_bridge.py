#!/usr/bin/env python3
"""Lightweight Telegram <-> live tmux `agy_proof` conversation bridge for @proofharness_bot.

Passive Q&A bridge + outbound proactive alert channel:
- No autonomous supervisor actions, steering, or cycle spam.
- Strictly locked to TELEGRAM_CHAT_ID from proof_harness/.env.
- Injects incoming Telegram messages directly into the live `tmux agy_proof` TUI
  (avoiding `agy -p --conversation` lock contention!) and reads the assistant's
  final reply from `transcript.jsonl` / `transcript_full.jsonl`, auto-tracking
  the active conversation even if its conversation ID changes!
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PROJECT_ROOT))

from core_engine.telegram import load_telegram_credentials

DEFAULT_CONV_ID = "0190fd37-c81c-48aa-80fc-36c5ab232c03"
CONV_STATE_FILE = PROJECT_ROOT / "data" / "personal" / "agy_proof_conv_id.txt"
BRAIN_DIR = Path("/home/sysadmin/.gemini/antigravity-cli/brain")
TMUX_SESSION = os.environ.get("AGY_PROOF_TMUX", "agy_proof")


def tg_call(token: str, method: str, payload: dict | None = None, timeout: int = 40) -> dict:
    url = f"https://api.telegram.org/bot{token}/{method}"
    data = json.dumps(payload or {}).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=data,
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return json.loads(resp.read().decode("utf-8"))


def send_text(token: str, chat_id: str, text: str) -> None:
    text = (text or "").strip() or "(empty response)"
    chunk_size = 3900
    for i in range(0, len(text), chunk_size):
        chunk = text[i : i + chunk_size]
        try:
            tg_call(
                token,
                "sendMessage",
                {
                    "chat_id": chat_id,
                    "text": chunk,
                    "disable_web_page_preview": True,
                },
                timeout=20,
            )
        except Exception as exc:
            print(f"[proof_tg] sendMessage error: {exc}", flush=True)


def keep_typing(token: str, chat_id: str, stop_evt: threading.Event) -> None:
    while not stop_evt.is_set():
        try:
            tg_call(token, "sendChatAction", {"chat_id": chat_id, "action": "typing"}, timeout=10)
        except Exception:
            pass
        stop_evt.wait(4.0)


def get_active_conv_id(cli_default: str) -> str:
    if CONV_STATE_FILE.is_file():
        cid = CONV_STATE_FILE.read_text(encoding="utf-8").strip()
        if cid:
            return cid
    return cli_default


def set_active_conv_id(conv_id: str) -> None:
    CONV_STATE_FILE.parent.mkdir(parents=True, exist_ok=True)
    CONV_STATE_FILE.write_text(conv_id.strip() + "\n", encoding="utf-8")


def list_recent_transcripts(limit: int = 8) -> list[tuple[str, Path]]:
    if not BRAIN_DIR.is_dir():
        return []
    found: list[tuple[float, str, Path]] = []
    for entry in BRAIN_DIR.iterdir():
        if not entry.is_dir() or len(entry.name) < 32:
            continue
        tlog = entry / ".system_generated" / "logs" / "transcript.jsonl"
        if tlog.is_file():
            try:
                found.append((tlog.stat().st_mtime, entry.name, tlog))
            except OSError:
                pass
    found.sort(reverse=True)
    return [(cid, p) for _, cid, p in found[:limit]]


def read_full_content(conv_id: str, step_index: int, fallback: str) -> str:
    full_path = BRAIN_DIR / conv_id / ".system_generated" / "logs" / "transcript_full.jsonl"
    if not full_path.is_file():
        return fallback
    try:
        with full_path.open("r", encoding="utf-8") as fh:
            for line in fh:
                if f'"step_index":{step_index},' in line or f'"step_index": {step_index},' in line:
                    d = json.loads(line)
                    if d.get("step_index") == step_index and d.get("content"):
                        return str(d["content"])
    except Exception:
        pass
    return fallback


def tmux_has_session(name: str) -> bool:
    r = subprocess.run(["tmux", "has-session", "-t", name], capture_output=True)
    return r.returncode == 0


def inject_and_wait_reply(
    user_text: str,
    default_conv_id: str,
    timeout_sec: int = 300,
) -> str:
    if not tmux_has_session(TMUX_SESSION):
        return f"tmux session '{TMUX_SESSION}' is not running."

    tag = f"[TG:{int(time.time()) % 100000}]"
    clean_text = re.sub(r"[\r\n]+", " ", user_text).strip()
    injected = f"{tag} {clean_text}"

    # Snapshot candidate transcript files (pinned + top recent) before injection
    preferred_cid = get_active_conv_id(default_conv_id)
    candidates: dict[str, Path] = {}
    pref_path = BRAIN_DIR / preferred_cid / ".system_generated" / "logs" / "transcript.jsonl"
    if pref_path.is_file():
        candidates[preferred_cid] = pref_path
    for cid, p in list_recent_transcripts(8):
        candidates.setdefault(cid, p)

    offsets: dict[str, int] = {}
    for cid, p in candidates.items():
        try:
            offsets[cid] = max(0, p.stat().st_size - 4096)
        except OSError:
            offsets[cid] = 0

    print(f"[proof_tg] Injecting into tmux '{TMUX_SESSION}': {injected[:100]!r}", flush=True)
    subprocess.run(["tmux", "send-keys", "-t", TMUX_SESSION, "-l", injected], check=True)
    time.sleep(0.25)
    subprocess.run(["tmux", "send-keys", "-t", TMUX_SESSION, "Enter"], check=True)

    start = time.time()
    matched_conv: str | None = None
    input_step_idx: int = -1
    last_reply_step: int = -1
    last_reply_text: str = ""
    last_reply_time: float = 0.0

    while time.time() - start < timeout_sec:
        time.sleep(0.6)
        # Also include any brand-new conversation directory created after injection
        if matched_conv is None:
            for cid, p in list_recent_transcripts(5):
                if cid not in candidates:
                    candidates[cid] = p
                    offsets[cid] = 0

        scan_list = [(matched_conv, candidates[matched_conv])] if matched_conv else list(candidates.items())
        for cid, p in scan_list:
            try:
                size = p.stat().st_size
            except OSError:
                continue
            if size <= offsets.get(cid, 0):
                continue
            try:
                with p.open("r", encoding="utf-8") as fh:
                    fh.seek(offsets.get(cid, 0))
                    chunk = fh.read()
            except OSError:
                continue
            for line in chunk.splitlines():
                if not line.startswith("{"):
                    continue
                try:
                    d = json.loads(line)
                except json.JSONDecodeError:
                    continue
                step = d.get("step_index", -1)
                etype = d.get("type", "")
                status = d.get("status", "")
                content = (d.get("content") or "").strip()

                if matched_conv is None and etype == "USER_INPUT" and tag in content:
                    matched_conv = cid
                    input_step_idx = step
                    if cid != preferred_cid:
                        set_active_conv_id(cid)
                        print(f"[proof_tg] Auto-rebound active conv -> {cid}", flush=True)
                    print(f"[proof_tg] Matched USER_INPUT in {cid[:8]}... at step {step}", flush=True)

                if matched_conv == cid and step > input_step_idx:
                    if etype == "PLANNER_RESPONSE" and status == "DONE" and content and content != "✓":
                        if step > last_reply_step:
                            if d.get("truncated_fields"):
                                content = read_full_content(cid, step, content)
                            last_reply_step = step
                            last_reply_text = content
                            last_reply_time = time.time()
                    elif etype in ("GENERIC", "SYSTEM_MESSAGE") and step > last_reply_step:
                        # A tool call happened after a partial message; keep waiting for final answer
                        last_reply_time = 0.0

        # Once we have a non-empty PLANNER_RESPONSE and no new tool step starts for 2.0s, return it!
        if last_reply_text and last_reply_time > 0 and (time.time() - last_reply_time) >= 2.0:
            return last_reply_text

    if last_reply_text:
        return last_reply_text
    return "Timed out waiting for agy_proof to reply."


def main() -> int:
    parser = argparse.ArgumentParser(description="Telegram <-> tmux agy_proof Q&A bridge")
    parser.add_argument(
        "--conversation",
        default=os.environ.get("AGY_PROOF_CONV_ID", DEFAULT_CONV_ID),
        help="Default Antigravity conversation ID",
    )
    parser.add_argument(
        "--announce",
        action="store_true",
        help="Send a one-time startup confirmation message to Telegram",
    )
    args = parser.parse_args()

    token, allowed_chat_id = load_telegram_credentials(PROJECT_ROOT / ".env")
    allowed_chat_id = str(allowed_chat_id).strip()
    print(
        f"[proof_tg] Starting tmux bridge -> session={TMUX_SESSION}, "
        f"conv={get_active_conv_id(args.conversation)}, allowed_chat={allowed_chat_id}",
        flush=True,
    )

    offset = 0
    try:
        res = tg_call(token, "getUpdates", {"timeout": 0, "limit": 100}, timeout=15)
        updates = res.get("result") or []
        if updates:
            offset = updates[-1]["update_id"] + 1
            print(f"[proof_tg] Skipped {len(updates)} stale update(s), offset={offset}", flush=True)
    except Exception as exc:
        print(f"[proof_tg] Initial drain warning: {exc}", flush=True)

    if args.announce:
        send_text(
            token,
            allowed_chat_id,
            "Proof Harness bridge upgraded (direct tmux agy_proof mode — auto-tracks conversation IDs). "
            "Try asking me a question now!",
        )

    while True:
        try:
            res = tg_call(
                token,
                "getUpdates",
                {"offset": offset, "timeout": 30, "allowed_updates": ["message"]},
                timeout=40,
            )
            for upd in res.get("result") or []:
                offset = upd["update_id"] + 1
                msg = upd.get("message") or {}
                chat = msg.get("chat") or {}
                chat_id = str(chat.get("id", ""))
                text = (msg.get("text") or "").strip()
                if not text:
                    continue
                if chat_id != allowed_chat_id:
                    print(f"[proof_tg] Ignored unauthorized chat_id={chat_id}", flush=True)
                    continue
                low = text.lower()
                if low in ("/ping", "ping"):
                    cur = get_active_conv_id(args.conversation)
                    ok = tmux_has_session(TMUX_SESSION)
                    send_text(token, chat_id, f"pong (tmux={TMUX_SESSION} live={ok}, conv={cur[:8]}...)")
                    continue
                if low == "/conv":
                    send_text(token, chat_id, f"Active conversation: {get_active_conv_id(args.conversation)}")
                    continue
                if low.startswith("/bind "):
                    new_id = text.split(None, 1)[1].strip()
                    set_active_conv_id(new_id)
                    send_text(token, chat_id, f"Bound @proofharness_bot to conversation: {new_id}")
                    continue

                stop_evt = threading.Event()
                t = threading.Thread(target=keep_typing, args=(token, chat_id, stop_evt), daemon=True)
                t.start()
                try:
                    reply = inject_and_wait_reply(text, args.conversation)
                finally:
                    stop_evt.set()
                send_text(token, chat_id, reply)
        except urllib.error.HTTPError as exc:
            print(f"[proof_tg] HTTP error {exc.code}: {exc.reason}", flush=True)
            time.sleep(5)
        except Exception as exc:
            print(f"[proof_tg] Poll loop error: {exc}", flush=True)
            time.sleep(3)


if __name__ == "__main__":
    raise SystemExit(main())
