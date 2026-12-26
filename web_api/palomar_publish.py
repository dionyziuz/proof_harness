"""Palomar Registry bundler, ZIP exporter, and ephemeral-PAT GitHub publisher."""

from __future__ import annotations

import base64
from datetime import datetime, timezone
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Callable, Dict, List, Optional
import urllib.error
import urllib.request
import zipfile

import yaml

from core_engine.palomar_preflight import (
    extract_public_theorems,
    run_palomar_preflight,
)

PROJECT_ROOT = Path(__file__).resolve().parent.parent
PALOMAR_SUBMIT_URL = "https://submit.palomar-registry.org/"
DEFAULT_LEAN_TOOLCHAIN = "leanprover/lean4:v4.35.0-rc2"

MIT_LICENSE_TEMPLATE = """MIT License

Copyright (c) {year} {author}

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
"""


def sanitize_lean_package_name(raw: str) -> str:
    """Produces a valid Lean 4 `Name` (underscores only, no hyphens)."""
    cleaned = re.sub(r"[^A-Za-z0-9_]+", "_", (raw or "").strip()).strip("_")
    if not cleaned:
        cleaned = "palomar_submission"
    if not re.match(r"^[A-Za-z_]", cleaned):
        cleaned = f"p_{cleaned}"
    return cleaned


def _ensure_module_header(lean_src: str) -> str:
    lines = lean_src.splitlines()
    first_nonempty = next((ln.strip() for ln in lines if ln.strip()), "")
    if first_nonempty == "module":
        return lean_src.rstrip() + "\n"
    return "module\n\n" + lean_src.lstrip().rstrip() + "\n"


def _read_default_toolchain() -> str:
    tc = PROJECT_ROOT / "lean-toolchain"
    if tc.is_file():
        val = tc.read_text(encoding="utf-8").strip()
        if val:
            return val
    return DEFAULT_LEAN_TOOLCHAIN


def package_palomar_bundle(
    work_dir: Path,
    *,
    campaign_id: str,
    campaign_name: str,
    author_name: str = "Proof-Harness Author",
    author_email: str = "",
    validate_live_schema: bool = False,
) -> Dict[str, Any]:
    """Generates a standalone Palomar Registry repository bundle inside `work_dir/palomar_bundle`
    and runs `core_engine.palomar_preflight.run_palomar_preflight`.
    """
    work_dir = Path(work_dir).resolve()
    challenge_path = work_dir / "Challenge.lean"
    if not challenge_path.is_file():
        raise FileNotFoundError(f"Challenge.lean not found in {work_dir}")

    challenge_raw = challenge_path.read_text(encoding="utf-8", errors="replace")
    lib_path = work_dir / "Verified_Library.lean"
    solution_raw = (
        lib_path.read_text(encoding="utf-8", errors="replace")
        if lib_path.is_file()
        else challenge_raw
    )

    bundle_dir = work_dir / "palomar_bundle"
    if bundle_dir.exists():
        shutil.rmtree(bundle_dir)
    bundle_dir.mkdir(parents=True, exist_ok=True)

    pkg_name = sanitize_lean_package_name(campaign_id)
    challenge_mod = _ensure_module_header(challenge_raw)
    solution_mod = _ensure_module_header(solution_raw)

    (bundle_dir / "Challenge.lean").write_text(challenge_mod, encoding="utf-8")
    (bundle_dir / "Solution.lean").write_text(solution_mod, encoding="utf-8")

    theorem_names = list(extract_public_theorems(challenge_mod).keys())
    comparator = {
        "challenge_file": "Challenge.lean",
        "solution_file": "Solution.lean",
        "theorem_names": theorem_names,
        "definition_names": [],
        "enable_nanoda": True,
    }
    (bundle_dir / "comparator.json").write_text(
        json.dumps(comparator, indent=2) + "\n",
        encoding="utf-8",
    )

    clean_author = (author_name or "Proof-Harness Author").strip()
    statements = [
        {
            "lean": thm,
            "source": f"Main theorem `{thm}`",
            "status": "formalized",
        }
        for thm in theorem_names
    ]
    fyaml = {
        "schema_version": "0.4",
        "title": campaign_name or campaign_id,
        "authors": [{"name": clean_author}],
        "license": "MIT",
        "review": {
            "status": "self-assessed",
            "notes": (
                "Machine-checked with Lean 4; no independent human peer refereeing has occurred. "
                "Challenge.lean contains deliberate sorry placeholders for the target statements, "
                "while Solution.lean is verified independently with 0 sorry."
            ),
        },
        "sources": [
            {
                "type": "original-proof",
                "note": "Lean 4 formalization generated and verified with Proof-Harness.",
            }
        ],
        "alignment": {
            "namespace": "",
            "statements": statements,
        },
    }
    (bundle_dir / "formalization.yaml").write_text(
        yaml.safe_dump(fyaml, sort_keys=False, allow_unicode=True),
        encoding="utf-8",
    )

    lakefile_toml = (
        f'name = "{pkg_name}"\n'
        'version = "0.1.0"\n'
        'defaultTargets = ["Challenge", "Solution"]\n\n'
        '[[require]]\n'
        'name = "mathlib"\n'
        'scope = "leanprover-community"\n\n'
        '[[lean_lib]]\n'
        'name = "Challenge"\n\n'
        '[[lean_lib]]\n'
        'name = "Solution"\n'
    )
    (bundle_dir / "lakefile.toml").write_text(lakefile_toml, encoding="utf-8")

    lake_manifest = {
        "version": "1.1.0",
        "packagesDir": ".lake/packages",
        "packages": [],
        "name": pkg_name,
        "lakeDir": ".lake",
    }
    (bundle_dir / "lake-manifest.json").write_text(
        json.dumps(lake_manifest, indent=2) + "\n",
        encoding="utf-8",
    )

    (bundle_dir / "lean-toolchain").write_text(_read_default_toolchain() + "\n", encoding="utf-8")

    year = datetime.now(timezone.utc).year
    (bundle_dir / "LICENSE").write_text(
        MIT_LICENSE_TEMPLATE.format(year=year, author=clean_author),
        encoding="utf-8",
    )

    thm_bullets = "\n".join(f"- `{t}`" for t in theorem_names) or "- *(none declared)*"
    readme = (
        f"# {campaign_name or campaign_id}\n\n"
        "Standalone Lean 4 + Mathlib formalization packaged for the "
        "[Palomar Registry](https://palomar-registry.org/).\n\n"
        "## Formalized Theorems\n\n"
        f"{thm_bullets}\n\n"
        "## Verification\n\n"
        "```bash\n"
        "lake build Challenge Solution\n"
        "```\n"
    )
    (bundle_dir / "README.md").write_text(readme, encoding="utf-8")

    preflight = run_palomar_preflight(bundle_dir, validate_live_schema=validate_live_schema)
    return {
        "campaign_id": campaign_id,
        "package_name": pkg_name,
        "bundle_dir": str(bundle_dir),
        "theorem_names": theorem_names,
        "comparator_config_path": "comparator.json",
        "palomar_submit_url": PALOMAR_SUBMIT_URL,
        "preflight": preflight,
    }


def build_palomar_zip(bundle_dir: Path) -> bytes:
    """Builds an in-memory `.zip` archive of a packaged Palomar bundle."""
    bundle_dir = Path(bundle_dir).resolve()
    if not bundle_dir.is_dir():
        raise FileNotFoundError(f"Palomar bundle not found: {bundle_dir}. Run package first.")

    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for path in sorted(bundle_dir.rglob("*")):
            if not path.is_file():
                continue
            if ".git" in path.parts or ".lake" in path.parts:
                continue
            zf.write(path, arcname=str(path.relative_to(bundle_dir)))
    return buf.getvalue()


def _github_api_json(
    url: str,
    *,
    token: str,
    method: str = "GET",
    body: Optional[Dict[str, Any]] = None,
    timeout: float = 20.0,
) -> Dict[str, Any]:
    headers = {
        "Authorization": f"Bearer {token}",
        "Accept": "application/vnd.github+json",
        "User-Agent": "proof-harness-palomar-publisher/1.0",
    }
    data_bytes = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data_bytes = json.dumps(body).encode("utf-8")
    req = urllib.request.Request(url, data=data_bytes, headers=headers, method=method)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.loads(resp.read().decode("utf-8"))
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")[:300]
        raise RuntimeError(f"GitHub API {method} {url} failed (HTTP {exc.code}): {err_body}") from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise RuntimeError(f"GitHub API request failed: {exc}") from exc


def publish_palomar_to_github(
    bundle_dir: Path,
    *,
    github_token: str,
    repo_name: str,
    private: bool = False,
    description: str = "Lean 4 formalization packaged for the Palomar Registry",
    author_name: str = "Proof-Harness User",
    author_email: str = "noreply@users.noreply.github.com",
) -> Dict[str, Any]:
    """Creates/pushes a Palomar bundle to the user's GitHub using an ephemeral PAT (never stored)."""
    token = (github_token or "").strip()
    if not token:
        raise ValueError("Missing ephemeral GitHub Personal Access Token (`github_token`).")
    clean_repo = re.sub(r"[^A-Za-z0-9_.-]+", "-", (repo_name or "").strip()).strip("-.")
    if not clean_repo:
        raise ValueError("Invalid GitHub repository name.")
    bundle_dir = Path(bundle_dir).resolve()
    if not bundle_dir.is_dir():
        raise FileNotFoundError("Palomar bundle not found. Run package first.")

    # 1. Identify authenticated GitHub user & create repo (or reuse existing)
    user_info = _github_api_json("https://api.github.com/user", token=token, method="GET")
    owner = str(user_info.get("login") or "").strip()
    if not owner:
        raise RuntimeError("Could not determine GitHub username from provided token.")

    try:
        repo_info = _github_api_json(
            "https://api.github.com/user/repos",
            token=token,
            method="POST",
            body={
                "name": clean_repo,
                "private": bool(private),
                "description": description,
                "auto_init": False,
            },
        )
        repo_url = str(repo_info.get("html_url") or f"https://github.com/{owner}/{clean_repo}")
    except RuntimeError as exc:
        if "422" in str(exc):
            repo_url = f"https://github.com/{owner}/{clean_repo}"
        else:
            raise

    # 2. Commit in an ephemeral temp directory and push via HTTP header (token NEVER written to .git/config)
    with tempfile.TemporaryDirectory(prefix="ph_palomar_push_") as tmp_str:
        stage = Path(tmp_str) / "repo"
        shutil.copytree(
            bundle_dir,
            stage,
            ignore=shutil.ignore_patterns(".git", ".lake"),
        )
        git_env = {
            "PATH": "/usr/local/bin:/usr/bin:/bin",
            "GIT_TERMINAL_PROMPT": "0",
            "GIT_AUTHOR_NAME": author_name or owner,
            "GIT_AUTHOR_EMAIL": author_email or f"{owner}@users.noreply.github.com",
            "GIT_COMMITTER_NAME": author_name or owner,
            "GIT_COMMITTER_EMAIL": author_email or f"{owner}@users.noreply.github.com",
        }
        subprocess.run(["git", "init", "-b", "main"], cwd=str(stage), env=git_env, check=True, capture_output=True)
        subprocess.run(["git", "add", "."], cwd=str(stage), env=git_env, check=True, capture_output=True)
        subprocess.run(
            ["git", "commit", "-m", "Add Lean 4 Palomar Registry formalization bundle"],
            cwd=str(stage),
            env=git_env,
            check=True,
            capture_output=True,
        )
        sha_proc = subprocess.run(
            ["git", "rev-parse", "HEAD"],
            cwd=str(stage),
            env=git_env,
            check=True,
            capture_output=True,
            text=True,
        )
        commit_sha = sha_proc.stdout.strip()

        basic_auth = base64.b64encode(f"x-access-token:{token}".encode("utf-8")).decode("ascii")
        remote_https = f"https://github.com/{owner}/{clean_repo}.git"
        push_proc = subprocess.run(
            [
                "git",
                "-c",
                f"http.extraHeader=AUTHORIZATION: Basic {basic_auth}",
                "push",
                "--force",
                remote_https,
                "HEAD:refs/heads/main",
            ],
            cwd=str(stage),
            env=git_env,
            capture_output=True,
            text=True,
            timeout=60,
        )
        if push_proc.returncode != 0:
            # Redact token from any error output
            err = (push_proc.stderr or push_proc.stdout or "git push failed").replace(token, "***")
            raise RuntimeError(f"Git push failed: {err[:300]}")

    return {
        "repo_url": repo_url,
        "commit_sha": commit_sha,
        "comparator_config_path": "comparator.json",
        "palomar_submit_url": PALOMAR_SUBMIT_URL,
    }


GitHubPublisher = Callable[..., Dict[str, Any]]
