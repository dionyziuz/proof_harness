#!/usr/bin/env bash
# Self-Hostable Proof-Harness Web UI + FastAPI Launcher
#
# Environment Variables:
#   HOST                         Bind host (default: 127.0.0.1)
#   PORT                         Bind port (default: 8055)
#   GOOGLE_CLIENT_ID             Google Identity Services OAuth Client ID
#   PROOF_HARNESS_SESSION_SECRET HMAC-SHA256 secret for HttpOnly session cookies (ephemeral if unset)
#   PROOF_HARNESS_KEY_SECRET     Optional server secret to encrypt stored per-user BYOK API keys at rest
#   PROOF_HARNESS_DB_PATH        SQLite WAL database path (default: data/web_workspaces/proof_harness.db)
#   PROOF_HARNESS_ADMIN_EMAILS   Optional comma-separated admin emails (bypass 1-active-campaign limit)
#   DISABLE_AUTH                 Set to 1 for local dev/test bypass with a mock dev user
#
# Usage:
#   GOOGLE_CLIENT_ID=... ./scripts/start_web.sh
#   DISABLE_AUTH=1 HOST=127.0.0.1 PORT=8055 ./scripts/start_web.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
HARNESS_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

# Optionally load local .env (never committed) while preserving explicit env overrides
if [[ -f "$HARNESS_ROOT/.env" ]]; then
  set -a
  # shellcheck disable=SC1091
  source "$HARNESS_ROOT/.env"
  set +a
fi

HOST="${HOST:-127.0.0.1}"
PORT="${PORT:-8055}"
export GOOGLE_CLIENT_ID="${GOOGLE_CLIENT_ID:-}"
export DISABLE_AUTH="${DISABLE_AUTH:-0}"

if [[ -x "$HARNESS_ROOT/.venv/bin/python" ]]; then
  PYTHON_BIN="$HARNESS_ROOT/.venv/bin/python"
else
  PYTHON_BIN="$(command -v python3)"
fi

cd "$HARNESS_ROOT"
if [[ "$DISABLE_AUTH" == "1" || "$DISABLE_AUTH" == "true" ]]; then
  echo "Starting Proof-Harness Web UI + FastAPI on http://${HOST}:${PORT} (DISABLE_AUTH=1 local dev mode) ..."
else
  echo "Starting Proof-Harness Web UI + FastAPI on http://${HOST}:${PORT} (Google Sign-In enabled) ..."
fi
exec "$PYTHON_BIN" -m uvicorn web_api.server:app --host "$HOST" --port "$PORT"
