#!/usr/bin/env python3
"""Authenticate the retained finite pair proof receipt without rerunning Lean."""
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
raw = (HERE / "receipt.json").read_bytes()
receipt = json.loads(raw)

def check(path, expected):
    data = path.read_bytes()
    assert len(data) == expected["bytes"], (path, "byte count")
    assert sha256(data).hexdigest() == expected["sha256"], (path, "SHA-256")

check(ROOT / receipt["source"]["path"], receipt["source"])
check(HERE / receipt["object"]["path"], receipt["object"])
check(HERE / receipt["audit_source"]["path"], receipt["audit_source"])
assert receipt["result"] == "STRICT_COMPILE_AND_INDEPENDENT_KERNEL_ACCEPTED"
assert [c["label"] for c in receipt["commands"]] == ["version", "compile", "audit", "kernel"]
for command in receipt["commands"]:
    assert command["exit_code"] == 0, command["label"]
    for stream in ("stdout", "stderr"):
        check(HERE / command[stream]["path"], command[stream])
    if command["label"] in ("compile", "audit"):
        for option in ("-j1", "-DElab.async=false", "-DwarningAsError=true"):
            assert option in command["argv"]
source = (ROOT / receipt["source"]["path"]).read_text()
assert re.findall(r"^import (\S+)$", source, re.M) == ["Std", "Init.Data.Nat.Sqrt"]
assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source)
expected_names = {"DecreasingPairWeight7759." + name
    for name in re.findall(r"^theorem (\w+)", source, re.M)}
audit = (HERE / "audit.stdout.log").read_text()
reports = {name: [x.strip() for x in axioms.split(",") if x.strip()]
    for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", audit):
    assert name not in reports
    reports[name] = []
assert len(expected_names) == 14
assert set(reports) == expected_names
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(axioms) <= allowed for axioms in reports.values())
assert (HERE / "compile.stdout.log").read_bytes() == b""
assert (HERE / "kernel.stdout.log").read_text() == "replaying DecreasingPairWeight7759\n"
assert all((HERE / (name + ".stderr.log")).read_bytes() == b""
           for name in ("version", "compile", "audit", "kernel"))
result = {"result": "AUTHENTICATED", "receipt_sha256": sha256(raw).hexdigest(),
    "source": receipt["source"], "object": receipt["object"],
    "named_theorem_count": len(reports), "axiom_reports": reports,
    "raw_command_count": len(receipt["commands"]), "rehash_stream_count": 8}
(HERE / "authenticated.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({k: result[k] for k in ("result", "receipt_sha256", "named_theorem_count", "raw_command_count")}))
