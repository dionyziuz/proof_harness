#!/usr/bin/env bash
# Self-Hostable Proof-Harness Web UI + FastAPI Launcher
# Usage:
#   ./scripts/start_web.sh
#   HOST=0.0.0.0 PORT=8055 ./scripts/start_web.sh

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
HARNESS_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"

HOST="${HOST:-127.0.0.1}"
PORT="${PORT:-8055}"

if [[ -x "$HARNESS_ROOT/.venv/bin/python" ]]; then
  PYTHON_BIN="$HARNESS_ROOT/.venv/bin/python"
else
  PYTHON_BIN="$(command -v python3)"
fi

cd "$HARNESS_ROOT"
echo "Starting Proof-Harness Web UI + FastAPI on http://${HOST}:${PORT} ..."
exec "$PYTHON_BIN" -m uvicorn web_api.server:app --host "$HOST" --port "$PORT"
