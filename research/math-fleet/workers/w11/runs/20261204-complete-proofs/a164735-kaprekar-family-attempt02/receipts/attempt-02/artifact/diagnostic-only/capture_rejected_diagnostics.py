#!/usr/bin/env python3
"""Preserve full ordinary Lean diagnostics after an official rejection.

This script never grants acceptance and never edits the official checker or its
verdict. It compiles the exact source separately because check.sh intentionally
retains only the final 6000 characters of compiler messages.
"""
import argparse
import json
import os
from pathlib import Path
import shutil

from verify import checked_file, digest, invoke, read_json, require, runtime_snapshot, validate_request, write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("formal", "results", "packet"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    formal, results, packet = [p.resolve() for p in (args.formal, args.results, args.packet)]
    result = read_json(results / "result.json")
    if result.get("status") != "checker_rejected" or result.get("official_checked") is not False:
        return
    request = read_json(packet / "request.json")
    validate_request(request)
    require(result["proof_sha256"] == request["proof_sha256"], "result source mismatch")
    candidate, = [row for row in request["inputs"] if row["origin"] == "candidate"]
    checked_file(packet, candidate["input_path"], candidate)
    before = runtime_snapshot(formal, request)
    unchanged = {p: digest(p.read_bytes()) for p in results.rglob("*") if p.is_file()}
    diagnostics = results / "diagnostic-only"
    diagnostics.mkdir(exist_ok=False)
    shutil.copyfile(__file__, diagnostics / "capture_rejected_diagnostics.py")
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
           and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
    path = formal / "MathFleetW11RejectedDiagnostic.lean"
    created = False
    try:
        with path.open("xb") as out:
            created = True
            out.write((packet / candidate["input_path"]).read_bytes())
        rc = invoke(["lake", "env", "lean", "--json", path.name], formal,
                    diagnostics, "plain-lean", env, 600)
    finally:
        if created:
            path.unlink(missing_ok=True)
    rendered = []
    for line in (diagnostics / "plain-lean.stdout.log").read_text(errors="replace").splitlines():
        try:
            message = json.loads(line)
            position = message.get("pos", {})
            rendered.append(f"{candidate['path']}:{position.get('line', '?')}:{position.get('column', '?')}: "
                            f"{message.get('severity', 'message')}: {message.get('data', message)}")
        except (json.JSONDecodeError, AttributeError):
            rendered.append(line)
    (diagnostics / "compiler-full.log").write_text("\n".join(rendered) + "\n")
    require(runtime_snapshot(formal, request) == before, "diagnostic runtime changed")
    require(all(digest(p.read_bytes()) == sha for p, sha in unchanged.items()),
            "original checker receipt changed during diagnostics")
    write_json(diagnostics / "status.json", {
        "purpose": "Full compiler diagnostics only; no acceptance authority",
        "source_sha256": request["proof_sha256"], "exit_code": rc,
        "original_official_verdict": "rejected", "official_checked": False,
        "original_receipts_unchanged": True, "runtime_unchanged": True,
        "audit_performed_by_diagnostic": False,
    })


if __name__ == "__main__":
    main()
