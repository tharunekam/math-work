#!/usr/bin/env python3
"""Replay the frozen ternary Cayley proof using its ordinary canonical checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("job", type=Path, help="root containing evidence, formal and canonical checkouts")
    job = parser.parse_args().job.resolve()
    manifest_bytes = Path(__file__).with_name("manifest.json").read_bytes()
    manifest = json.loads(manifest_bytes)
    catalog = subprocess.check_output(
        ["git", "-C", str(job / "canonical"), "rev-parse", "HEAD:data/catalog.json"],
        text=True,
    ).strip()
    if catalog != manifest["canonical_catalog_git_blob"]:
        raise ValueError("The upstream catalog blob differs from the frozen manifest")

    sources = job / "evidence/research/math-fleet/workers/w868/ci"
    env = os.environ.copy()
    env.update(GITHUB_WORKSPACE=str(job), GITHUB_SHA=manifest["frozen_evidence_commit"])
    env.setdefault("LEAN_NUM_THREADS", "1")
    env.setdefault("RAYON_NUM_THREADS", "1")
    with tempfile.TemporaryDirectory(prefix="w868-followon-") as temp:
        verifier = Path(temp)
        for filename, expected in manifest["verifier_sources"].items():
            source = (sources / filename).read_bytes()
            if hashlib.sha256(source).hexdigest() != expected:
                raise ValueError(f"Verifier source differs: {filename}")
            (verifier / filename).write_bytes(source)
        (verifier / "canonical-modules-manifest.json").write_bytes(manifest_bytes)
        command = [sys.executable, "-u", str(verifier / "canonical_modules.py")]
        return subprocess.run(command, cwd=job, env=env, check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main())
