#!/usr/bin/env python3
"""Replay the five-word targets and their exact committed ordinary-import closure.

Use the checked-out run commit, not a mutable branch.  The generated input manifest
and the original/staged byte digests are retained by canonical_modules.py.
"""
import json
import os
from pathlib import Path
import subprocess

import canonical_modules as canonical
import hosted_modules as core

TARGETS = ["W868Draft.FiveWordSharpGap", "W868Draft.FiveWordProductGap",
           "W868Draft.FiniteUltrafilterSupport"]
PREFIX = "research/math-fleet/workers/w868/experiments/"


def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    evidence = workspace / "evidence"
    head = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"],
                                   text=True).strip()
    if head != os.environ["GITHUB_SHA"]:
        raise ValueError("Checkout does not match the immutable event commit")
    manifest = json.loads(Path(__file__).with_name("canonical-modules-manifest.json").read_bytes())
    manifest.update(description="Five-word recovery: complete ordinary-import closure",
                    canonical_base=os.environ["UPSTREAM_BASE"], target_modules=TARGETS,
                    modules=[])
    visited, visiting = set(), set()

    def visit(name):
        if name in visited:
            return
        if name in visiting:
            raise ValueError(f"Import cycle: {name}")
        parts = name.split(".")
        if len(parts) != 2 or parts[0] != "W868Draft":
            raise ValueError(f"Unexpected research module: {name}")
        visiting.add(name)
        path = PREFIX + parts[1] + ".lean"
        data = core.within(evidence, path).read_bytes()
        committed = subprocess.check_output(["git", "-C", str(evidence), "show", f"{head}:{path}"])
        if data != committed:
            raise ValueError(f"Worktree source differs from event commit: {path}")
        meta = canonical.metadata(data)
        for imported in meta["imports"]:
            if imported.startswith("W868Draft."):
                visit(imported)
            elif imported != canonical.PROBLEM_MODULE and imported.split(".")[0] not in {
                "Mathlib", "Std", "Lean", "Init"
            }:
                raise ValueError(f"Unexpected import of {name}: {imported}")
        manifest["modules"].append({
            "module": name, "repository_path": path, "source_commit": head,
            "sha256": core.sha256(data), "expected_declarations": meta["expected_declarations"],
        })
        visiting.remove(name)
        visited.add(name)

    for name in TARGETS:
        visit(name)
    path = workspace / "recovery-bootstrap" / "fiveword-input-manifest.json"
    core.write_json(path, manifest)
    os.environ["W868_CANONICAL_MANIFEST"] = str(path)
    return canonical.main()


if __name__ == "__main__":
    raise SystemExit(main())
