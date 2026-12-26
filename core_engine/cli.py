"""Command-line interface for Proof-Harness (Lean 4 Formal Theorem Prover).

Subcommands:
- ``lean``: Prove or verify a Lean 4 theorem via ``LeanProver`` / ``verify_lean4_kernel``.
- ``web``: Launch the FastAPI + Web UI campaign dashboard (``web_api.server:app``).
- ``preflight``: Run the pre-cycle-1 Challenge.lean / TestLemmas.lean preflight gate.
- ``treeshake``: Run dead-declaration tree-shaking on a ``Verified_Library.lean`` file.
"""

from __future__ import annotations

import argparse
import logging
import subprocess
import sys
from pathlib import Path
from typing import Optional

from rich.console import Console
from rich.panel import Panel

logging.getLogger("httpx").setLevel(logging.WARNING)
logging.getLogger("httpcore").setLevel(logging.WARNING)

from .config import configure_env_file
from .tree_shaker import tree_shake_library

console = Console()
PROJECT_ROOT = Path(__file__).resolve().parent.parent


def cmd_lean(args: argparse.Namespace) -> None:
    """Delegate Lean 4 proving / verification to ``scripts/run_lean_prover.py``."""
    script = PROJECT_ROOT / "scripts" / "run_lean_prover.py"
    if not script.is_file():
        console.print(f"[bold red]Error:[/bold red] Missing runner script: {script}")
        sys.exit(1)

    cmd = [sys.executable, str(script)]
    if args.env_file:
        cmd.extend(["--env-file", str(args.env_file)])
    if args.verify_only:
        cmd.extend(["--verify-only", str(args.verify_only)])
    if args.problem_file:
        cmd.extend(["--problem-file", str(args.problem_file)])
    if args.output:
        cmd.extend(["--output", str(args.output)])
    if args.max_iterations is not None:
        cmd.extend(["--max-iterations", str(args.max_iterations)])
    if args.problem:
        cmd.append(" ".join(args.problem))
    cmd.extend(args.extra_args or [])

    raise SystemExit(subprocess.call(cmd))


def cmd_web(args: argparse.Namespace) -> None:
    """Launch the self-hostable Proof-Harness Web UI + FastAPI backend."""
    try:
        import uvicorn
    except ImportError:
        console.print(
            "[bold red]Error:[/bold red] uvicorn is not installed. "
            "Install with: pip install uvicorn fastapi"
        )
        sys.exit(1)

    console.print(
        Panel(
            f"[bold cyan]Proof-Harness Lean 4 Web UI[/bold cyan]\n"
            f"Listening on [green]http://{args.host}:{args.port}[/green]",
            title="Web Server",
        )
    )
    uvicorn.run(
        "web_api.server:app",
        host=args.host,
        port=args.port,
        reload=args.reload,
    )


def cmd_preflight(args: argparse.Namespace) -> None:
    """Run the Challenge.lean & TestLemmas.lean preflight verification gate."""
    script = PROJECT_ROOT / "scripts" / "preflight_challenge.py"
    if not script.is_file():
        console.print(f"[bold red]Error:[/bold red] Missing preflight script: {script}")
        sys.exit(1)

    cmd = [sys.executable, str(script), "--work-dir", str(args.work_dir)]
    if args.task_file:
        cmd.extend(["--task-file", str(args.task_file)])
    if args.validator_root:
        cmd.extend(["--validator-root", str(args.validator_root)])
    if args.timeout is not None:
        cmd.extend(["--timeout", str(args.timeout)])
    raise SystemExit(subprocess.call(cmd))


def cmd_treeshake(args: argparse.Namespace) -> None:
    """Prune unreachable Lean 4 declarations from Verified_Library.lean."""
    lib_path = Path(args.library).resolve()
    if not lib_path.is_file():
        console.print(f"[bold red]Error:[/bold red] Library file not found: {lib_path}")
        sys.exit(1)

    work_dir = Path(args.work_dir).resolve() if args.work_dir else lib_path.parent
    result = tree_shake_library(
        work_dir=work_dir,
        library_path=lib_path,
        validator_root=Path(args.validator_root) if args.validator_root else None,
        recent_cycles=args.recent_cycles,
        min_pruned_lines=args.min_pruned_lines,
        dry_run=args.dry_run,
    )
    status = "[bold green]APPLIED[/bold green]" if result.applied else "[bold yellow]SKIPPED[/bold yellow]"
    console.print(
        Panel(
            f"Status: {status} ({result.reason})\n"
            f"Lines: {result.before_lines} -> {result.after_lines} "
            f"(pruned {result.pruned_lines} lines / {result.pruned_declarations} declarations)",
            title="Lean 4 Tree-Shaker",
        )
    )
    if result.error:
        console.print(f"[bold red]Error:[/bold red] {result.error}")
        sys.exit(1)


def main(argv: Optional[list[str]] = None) -> None:
    env_parent = argparse.ArgumentParser(add_help=False)
    env_parent.add_argument(
        "--env-file",
        "-e",
        type=Path,
        default=None,
        help="Path to .env configuration file to load (default: .env)",
    )

    parser = argparse.ArgumentParser(
        prog="proof-harness",
        description="Proof-Harness: Autonomous Lean 4 Formal Theorem Proving CLI",
        parents=[env_parent],
    )
    subparsers = parser.add_subparsers(dest="command", help="Lean 4 command to run")

    # lean
    lean_p = subparsers.add_parser(
        "lean",
        parents=[env_parent],
        help="Prove or kernel-verify a Lean 4 theorem",
    )
    lean_p.add_argument("problem", nargs="*", help="Theorem statement or Lean 4 specification")
    lean_p.add_argument("--verify-only", type=Path, default=None, help="Verify an existing .lean file with #print axioms")
    lean_p.add_argument("--problem-file", type=Path, default=None, help="Read theorem specification from a file")
    lean_p.add_argument("--output", "-o", type=Path, default=None, help="Output .lean artifact path")
    lean_p.add_argument("--max-iterations", "--max-turns", dest="max_iterations", type=int, default=None, help="Max proving iterations")
    lean_p.add_argument("extra_args", nargs=argparse.REMAINDER, help="Extra arguments forwarded to run_lean_prover.py")
    lean_p.set_defaults(func=cmd_lean)

    # web
    web_p = subparsers.add_parser(
        "web",
        parents=[env_parent],
        help="Launch the Proof-Harness Web UI + FastAPI server",
    )
    web_p.add_argument("--host", default="127.0.0.1", help="Bind host (default: 127.0.0.1)")
    web_p.add_argument("--port", type=int, default=8055, help="Bind port (default: 8055)")
    web_p.add_argument("--reload", action="store_true", help="Enable uvicorn auto-reload")
    web_p.set_defaults(func=cmd_web)

    # preflight
    pre_p = subparsers.add_parser(
        "preflight",
        parents=[env_parent],
        help="Compile-check Challenge.lean and TestLemmas.lean before launching a campaign",
    )
    pre_p.add_argument("--work-dir", type=Path, required=True, help="Campaign working directory")
    pre_p.add_argument("--task-file", type=Path, default=None, help="Optional task JSON file")
    pre_p.add_argument("--validator-root", type=Path, default=None, help="Path to Lean validator Lake project")
    pre_p.add_argument("--timeout", type=int, default=None, help="Per-file Lean compile timeout in seconds")
    pre_p.set_defaults(func=cmd_preflight)

    # treeshake
    ts_p = subparsers.add_parser(
        "treeshake",
        parents=[env_parent],
        help="Prune unreachable Lean 4 declarations from Verified_Library.lean",
    )
    ts_p.add_argument("library", type=Path, help="Path to Verified_Library.lean")
    ts_p.add_argument("--work-dir", type=Path, default=None, help="Campaign working directory (default: library parent)")
    ts_p.add_argument("--validator-root", type=Path, default=None, help="Path to Lean validator Lake project")
    ts_p.add_argument("--recent-cycles", type=int, default=3, help="Preserve declarations from the last N cycles (default: 3)")
    ts_p.add_argument("--min-pruned-lines", type=int, default=500, help="Minimum lines to prune before applying (default: 500)")
    ts_p.add_argument("--dry-run", action="store_true", help="Compute pruned lines without modifying the library")
    ts_p.set_defaults(func=cmd_treeshake)

    args = parser.parse_args(argv)
    if getattr(args, "env_file", None):
        configure_env_file(args.env_file)
    if not args.command:
        parser.print_help()
        sys.exit(0)

    args.func(args)


if __name__ == "__main__":
    main()
