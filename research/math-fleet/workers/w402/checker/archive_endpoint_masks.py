"""Bind the actual stock-kernel exit and axiom report to the generic path theorem."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys


def main(code):
    folder = Path("replay")
    source = folder / "EndpointMasks.lean"
    obj = folder / "EndpointMasks.olean"
    raw = (folder / "receipts/endpoint.log").read_bytes()
    text = raw.decode("utf-8-sig", errors="replace")
    names = ["W402.EndpointMasks.member_unionMasks", "W402.EndpointMasks.endpoints_iff"]
    reports = {}
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", text)
        if match:
            reports[name] = [x.strip() for x in (match[1] or "").split(",") if x.strip()]
    passed = (code == 0 and obj.exists() and set(reports) == set(names)
              and all(set(v) <= {"propext", "Classical.choice", "Quot.sound"} for v in reports.values()))
    r = {"source_commit":os.environ["GITHUB_SHA"], "source_sha256":sha256(source.read_bytes()).hexdigest(),
         "command":["lean","-j1","-DwarningAsError=true","-o","EndpointMasks.olean","EndpointMasks.lean"],
         "exit":code, "lean_version":(folder/"receipts/lean-version.txt").read_text(encoding="utf-8-sig").strip(),
         "stdout_sha256":sha256(raw).hexdigest(), "axioms":reports, "passed":passed,
         "object_sha256":sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
    (folder/"receipts/endpoint.json").write_text(json.dumps(r, indent=2)+"\n", encoding="utf-8")
    print("W402_ENDPOINT_THEOREMS " + json.dumps(r), flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main(int(sys.argv[1])))
