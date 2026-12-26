#!/usr/bin/env bash
# Unified 3-Tier Proving Launcher for proof_harness
# Usage:
#   ./scripts/launch_tier.sh <low|medium|high> <tmux_session> <work_dir> <task_json> [cycles] [rss_gb]
#
# Tiers:
#   low    : RTX 5090 Qwen 4 35B-A3B turns (0 cloud tokens) + Neon Medium skeleton/escalation + Neon High steering + Neon XHigh audit
#   medium : Neon Medium turns + Neon High steering + Neon XHigh audit
#   high   : Neon High turns + Neon High steering + Neon XHigh audit (SP v2 frontier tier)

set -euo pipefail

TIER="${1:?Usage: $0 <low|medium|high> <tmux_session> <work_dir> <task_json> [cycles] [rss_gb]}"
TMUX_SESSION="${2:?Missing tmux_session}"
WORK_DIR="${3:?Missing work_dir}"
TASK_JSON="${4:?Missing task_json}"
if [[ "$TIER" == "low" ]]; then
  DEFAULT_CYCLES=10
else
  DEFAULT_CYCLES=5
fi
CYCLES="${5:-$DEFAULT_CYCLES}"
RSS_GB="${6:-16.0}"

HARNESS_ROOT="/home/sysadmin/Documents/github/proof_harness"

case "$TIER" in
  low)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.physics_qwen"
      --prover-base-url "${LOCAL_QWEN_BASE_URL:-http://192.168.4.25:8000/v1}"
      --prover-model "${LOCAL_QWEN_MODEL:-default}"
      --escalation-model "gemini-4-neon-medium"
      --skeleton-model "gemini-4-neon-medium"
    )
    if [[ -n "${LOCAL_QWEN_API_KEY:-}" ]]; then
      PROVER_ARGS+=(--prover-api-key "$LOCAL_QWEN_API_KEY")
    fi
    ;;
  medium)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.neon.medium"
      --prover-base-url "http://127.0.0.1:8091/v1"
      --prover-model "gemini-4-neon-medium"
    )
    ;;
  high)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.neon"
      --prover-base-url "http://127.0.0.1:8091/v1"
      --prover-model "gemini-4-neon-high"
    )
    ;;
  *)
    echo "ERROR: Unknown tier '$TIER'. Must be one of: low, medium, high." >&2
    exit 1
    ;;
esac

if [[ "${SKIP_PREFLIGHT:-0}" != "1" ]]; then
  echo "Running pre-Cycle-1 challenge preflight gate..."
  "$HARNESS_ROOT/.venv/bin/python3" "$HARNESS_ROOT/scripts/preflight_challenge.py" \
    --work-dir "$WORK_DIR" \
    --task-file "$TASK_JSON"
fi

DIVERSITY_FLAG="${ENABLE_DIVERSITY_BRANCHING:-1}"
TREESHAKE_FLAG="${ENABLE_AUTO_TREESHAKE:-1}"
CMD="cd $HARNESS_ROOT && PROVER_MAX_RSS_GB=$RSS_GB ENABLE_CARBON_TRANCHE_AUDIT=1 ENABLE_DIVERSITY_BRANCHING=$DIVERSITY_FLAG ENABLE_AUTO_TREESHAKE=$TREESHAKE_FLAG .venv/bin/python3 data/personal/numbertheory/run_autonomous_loop.py --work-dir $WORK_DIR --task-file $TASK_JSON ${PROVER_ARGS[*]} --cycles $CYCLES --repair-attempts 4 --allow-overtime; exec bash"

if tmux has-session -t "$TMUX_SESSION" 2>/dev/null; then
  echo "ERROR: tmux session '$TMUX_SESSION' already exists. Kill it or send-keys manually." >&2
  exit 1
fi

tmux new-session -d -s "$TMUX_SESSION" "bash -lc '$CMD'"
echo "Launched tier=$TIER in tmux=$TMUX_SESSION (cycles=$CYCLES, rss=${RSS_GB}GB)"
