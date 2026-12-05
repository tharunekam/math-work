#!/usr/bin/env python3
"""Bind a completed W92 source to the upstream lint identity and official checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

TARGET = "Erdos470.erdos_470.parts.ii"
PIN = "ab2cc0806bb982e6b8a0704a38fea3a2556dd2dc"
PROOF = f"proofs/{TARGET}.lean"

def atomic_write(path, content):
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(content)
        tmp = Path(f.name)
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--checker", required=True, type=Path,
                        help="Clean checkout of lefttosolve2/open-math-agents with tools/ and data/")
    args = parser.parse_args()
    packet = Path(__file__).resolve().parent
    checker = args.checker.resolve()
    def git(*args):
        return subprocess.check_output(["git", "-C", str(checker), *args], text=True).strip()
    if git("rev-parse", "HEAD") != PIN or git("status", "--porcelain", "--", "tools/", "data/"):
        parser.error("checker HEAD or tools/data differ from the pinned checkout")
    if git("ls-tree", "HEAD", "--", PROOF):
        parser.error("the pinned repository already contains the requested root proof")
    content = args.candidate.read_bytes()
    request = json.loads((packet / "request.json").read_bytes())
    if (request.get("checker_commit"), request.get("target_id")) != (PIN, TARGET):
        parser.error("the packet targets a different checker or theorem")
    cat = json.loads((checker / "data/catalog.json").read_bytes())
    row = next((r for r in cat["problems"] if r["id"] == TARGET), None)
    if not row or row["decl"] != TARGET or cat["meta"]["upstreamCommit"] != request["formal_commit"]:
        parser.error("catalog target or Formal Conjectures pin differs")
    with tempfile.TemporaryDirectory() as tmp:
        proof = Path(tmp) / PROOF
        proof.parent.mkdir()
        proof.write_bytes(content)
        proc = subprocess.run(["python3", "-I", str(checker / "tools/lint.py"),
                               PROOF, str(checker / "data/catalog.json")],
                              cwd=tmp, capture_output=True, text=True)
        if proc.returncode:
            parser.exit(1, proc.stdout + proc.stderr)
        lint = json.loads(proc.stdout)
    polarity = lint.get("polarity")
    theorem = {"proof": "OMA.solution", "disproof": "OMA.disproof"}.get(polarity)
    if theorem is None:
        parser.error("the pinned linter did not recognize an exact proof or disproof")
    expected = dict(file=PROOF, type="proof", problem=TARGET, theorem=theorem,
                    target=f"type_of% @{TARGET}", imports=row["module"], prerequisite=None)
    if lint.get("ok") is not True or lint.get("errors") != []:
        parser.error("the pinned linter returned an unaccepted result")
    for key, value in expected.items():
        if lint.get(key) != value:
            parser.error(f"mismatched upstream lint field {key}: {lint.get(key)!r}")
    for key in ("skipAxiomsOf", "placeholders", "hypotheses"):
        if lint.get(key) is not None:
            parser.error(f"unexpected extra obligation: {key}")
    rel = f"sources/{TARGET}.lean"
    digest = hashlib.sha256(content).hexdigest()
    request.update(mode="official", sources=[dict(path=rel, sha256=digest)], expected_lint=expected)
    for key in ("imports", "require_axiom_audit"):
        request.pop(key, None)
    atomic_write(packet / rel, content)
    atomic_write(packet / "request.json", (json.dumps(request, indent=2) + "\n").encode())
    print(f"Prepared {PROOF} for pinned official checking, SHA256 {digest}")

if __name__ == "__main__":
    main()
