#!/usr/bin/env bash
# Unified 6-Tier Proving Launcher for proof_harness (powered by core_engine/campaign_runner.py)
# Usage:
#   ./scripts/launch_tier.sh [--dry-run] <low|standard|medium|high|claude_medium|claude_high> <tmux_session> <work_dir> <task_json> [cycles] [rss_gb] [--dry-run]
#
# Tiers:
#   low           : RTX 5090 Qwen 4 35B-A3B turns (0 cloud tokens) + Muse Ember 1.1 skeleton/escalation + Neon Medium synthesis + Neon High audit
#   standard      : Meta Muse Ember 1.1 (reasoning_effort=high, alias: ember) turns + Muse Ember 1.1 skeleton/escalation + Neon High synthesis + Neon XHigh audit
#   medium        : Neon Medium turns + Neon High synthesis + Neon XHigh audit
#   high          : Neon High turns + Neon High synthesis + Neon XHigh audit (SP v2 frontier tier)
#   claude_medium : Full Claude 5.5 (0 Gemini tokens) — Sonnet 5.5 High turns + Opus 5.5 Medium synthesis + Opus 5.5 High audit
#   claude_high   : Full Claude 5.5 (0 Gemini tokens) — Opus 5.5 High turns + Opus 5.5 High synthesis + Opus 5.5 High audit

set -euo pipefail

DRY_RUN=0
POSITIONAL=()
for arg in "$@"; do
  if [[ "$arg" == "--dry-run" ]]; then
    DRY_RUN=1
  else
    POSITIONAL+=("$arg")
  fi
done
set -- "${POSITIONAL[@]}"

TIER="${1:?Usage: $0 [--dry-run] <low|standard|medium|high|claude_medium|claude_high> <tmux_session> <work_dir> <task_json> [cycles] [rss_gb]}"
TMUX_SESSION="${2:?Missing tmux_session}"
WORK_DIR="${3:?Missing work_dir}"
TASK_JSON="${4:?Missing task_json}"
if [[ "$TIER" == "low" || "$TIER" == "standard" || "$TIER" == "ember" ]]; then
  DEFAULT_CYCLES=10
else
  DEFAULT_CYCLES=5
fi
CYCLES="${5:-$DEFAULT_CYCLES}"
RSS_GB="${6:-16.0}"

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
HARNESS_ROOT="${PROOF_HARNESS_ROOT:-$(cd "$SCRIPT_DIR/.." && pwd)}"

case "$TIER" in
  low)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.physics_qwen"
      --prover-base-url "${LOCAL_QWEN_BASE_URL:-http://192.168.4.25:8000/v1}"
      --prover-model "${LOCAL_QWEN_MODEL:-default}"
      --escalation-model "${MUSE_EMBER_MODEL:-muse-ember-1.1}"
      --escalation-base-url "${MUSE_EMBER_BASE_URL:-https://api.meta.ai/v1}"
      --skeleton-model "${MUSE_EMBER_MODEL:-muse-ember-1.1}"
      --skeleton-base-url "${MUSE_EMBER_BASE_URL:-https://api.meta.ai/v1}"
    )
    if [[ -n "${LOCAL_QWEN_API_KEY:-}" ]]; then
      PROVER_ARGS+=(--prover-api-key "$LOCAL_QWEN_API_KEY")
    fi
    ;;
  standard|ember)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.ember"
      --prover-base-url "${MUSE_EMBER_BASE_URL:-https://api.meta.ai/v1}"
      --prover-model "${MUSE_EMBER_MODEL:-muse-ember-1.1}"
      --escalation-model "${MUSE_EMBER_MODEL:-muse-ember-1.1}"
      --escalation-base-url "${MUSE_EMBER_BASE_URL:-https://api.meta.ai/v1}"
      --skeleton-model "${MUSE_EMBER_MODEL:-muse-ember-1.1}"
      --skeleton-base-url "${MUSE_EMBER_BASE_URL:-https://api.meta.ai/v1}"
    )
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
  claude_medium)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.claude.medium"
      --prover-base-url "http://127.0.0.1:8091/v1"
      --prover-model "claude-sonnet-5-5-high"
    )
    ;;
  claude_high)
    PROVER_ARGS=(
      --prover-env-file "$HARNESS_ROOT/.env.claude.high"
      --prover-base-url "http://127.0.0.1:8091/v1"
      --prover-model "claude-opus-5-5-high"
    )
    ;;
  *)
    echo "ERROR: Unknown tier '$TIER'. Must be one of: low, standard, medium, high, claude_medium, claude_high." >&2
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
EMBER_KEY_LOAD=""
EMBER_KEY_ARGS=""
if [[ "$TIER" == "low" || "$TIER" == "standard" || "$TIER" == "ember" ]]; then
  EMBER_KEY_LOAD="EMBER_KEY=\$(grep -m1 ^PRIME_MATH_API_KEY= $HARNESS_ROOT/.env.ember | cut -d= -f2- | tr -d \\\"\\047\\ ); "
  EMBER_KEY_ARGS="--escalation-api-key \"\$EMBER_KEY\" --skeleton-api-key \"\$EMBER_KEY\""
fi
if [[ "$TIER" == "low" ]]; then
  SYNTH_MODEL="${SYNTH_PRIMARY_MODEL:-gemini-4-neon-medium}"
  AUDIT_MODEL="${TRANCHE_AUDIT_MODEL:-gemini-4-neon-high}"
elif [[ "$TIER" == "claude_medium" ]]; then
  SYNTH_MODEL="${SYNTH_PRIMARY_MODEL:-claude-opus-5-5-medium}"
  AUDIT_MODEL="${TRANCHE_AUDIT_MODEL:-claude-opus-5-5-high}"
elif [[ "$TIER" == "claude_high" ]]; then
  SYNTH_MODEL="${SYNTH_PRIMARY_MODEL:-claude-opus-5-5-high}"
  AUDIT_MODEL="${TRANCHE_AUDIT_MODEL:-claude-opus-5-5-high}"
else
  SYNTH_MODEL="${SYNTH_PRIMARY_MODEL:-gemini-4-neon-high}"
  AUDIT_MODEL="${TRANCHE_AUDIT_MODEL:-gemini-4-neon-xhigh}"
fi

PROVER_SCRIPT_ARG=""
DEFAULT_PROVER_SCRIPT="${PROOF_HARNESS_PROVER_SCRIPT:-$HARNESS_ROOT/data/personal/numbertheory/run_conjectures_prover.py}"
if [[ -f "$DEFAULT_PROVER_SCRIPT" ]]; then
  PROVER_SCRIPT_ARG="--prover-script $DEFAULT_PROVER_SCRIPT"
fi

CMD="cd $HARNESS_ROOT && ${EMBER_KEY_LOAD}SYNTH_PRIMARY_MODEL=$SYNTH_MODEL TRANCHE_AUDIT_MODEL=$AUDIT_MODEL PROVER_MAX_RSS_GB=$RSS_GB ENABLE_CARBON_TRANCHE_AUDIT=1 ENABLE_DIVERSITY_BRANCHING=$DIVERSITY_FLAG ENABLE_AUTO_TREESHAKE=$TREESHAKE_FLAG .venv/bin/python3 -m core_engine.campaign_runner --work-dir $WORK_DIR --task-file $TASK_JSON ${PROVER_SCRIPT_ARG} ${PROVER_ARGS[*]} ${EMBER_KEY_ARGS} --cycles $CYCLES --repair-attempts 4 --allow-overtime; exec bash"

if [[ "$DRY_RUN" == "1" ]]; then
  echo "[DRY-RUN] tier=$TIER tmux=$TMUX_SESSION work_dir=$WORK_DIR task_json=$TASK_JSON cycles=$CYCLES rss=${RSS_GB}GB"
  echo "[DRY-RUN] synth_model=$SYNTH_MODEL audit_model=$AUDIT_MODEL"
  echo "[DRY-RUN] cmd=$CMD"
  exit 0
fi

if tmux has-session -t "$TMUX_SESSION" 2>/dev/null; then
  echo "ERROR: tmux session '$TMUX_SESSION' already exists. Kill it or send-keys manually." >&2
  exit 1
fi

tmux new-session -d -s "$TMUX_SESSION" "bash -lc '$CMD'"
echo "Launched tier=$TIER in tmux=$TMUX_SESSION (cycles=$CYCLES, rss=${RSS_GB}GB)"
