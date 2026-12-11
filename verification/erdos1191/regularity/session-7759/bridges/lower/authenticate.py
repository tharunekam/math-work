#!/usr/bin/env python3
"""Rehash the retained source, object and exact compiler/kernel evidence."""
from hashlib import sha256
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
raw = (HERE / "receipt.json").read_bytes()
r = json.loads(raw)

def check(path, item):
    data = path.read_bytes()
    assert len(data) == item["bytes"], (str(path), "bytes")
    assert sha256(data).hexdigest() == item["sha256"], (str(path), "sha256")

assert r["result"] == "EXACT_LOWER_BRIDGE_STRICT_AND_KERNEL_ACCEPTED"
assert len(r["sources"]) == 4 and len(r["objects"]) == 4
for s in r["sources"]:
    check(ROOT / s["path"], s)
for o in r["objects"]:
    check(HERE / o["path"], o)
check(HERE / r["audit_source"]["path"], r["audit_source"])
assert len(r["commands"]) == 10
for c in r["commands"]:
    assert c["exit_code"] == 0
    for stream in ("stdout", "stderr"):
        check(HERE / c[stream]["path"], c[stream])
    assert c["stderr"]["bytes"] == 0
    if c["label"].startswith("compile-") or c["label"] == "audit":
        assert all(flag in c["argv"] for flag in
                   ("-j1", "-DElab.async=false", "-DwarningAsError=true"))
    if c["label"].startswith("compile-"):
        assert c["stdout"]["bytes"] == 0
    if c["label"].startswith("kernel-"):
        assert (HERE / c["stdout"]["path"]).read_text() == "replaying " + c["argv"][-1] + "\n"
names = []
for name in ["EndpointWeightCore7759", "EndpointMassLower7759"]:
    source = (ROOT / "lemmas" / (name + ".lean")).read_text()
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source)
    names += [name + "." + n for n in re.findall(r"^theorem (\w+)", source, re.M)]
assert len(names) == 22 and names == r["owned_public_theorems"]
audit = (HERE / "audit.stdout.log").read_text()
reports = {name: [s.strip() for s in ax.split(",") if s.strip()]
    for name, ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit)}
for name in re.findall(r"'([^']+)' does not depend on any axioms", audit):
    assert name not in reports
    reports[name] = []
assert set(reports) == set(names) and reports == r["axiom_reports"]
assert all(set(ax) <= {"propext", "Classical.choice", "Quot.sound"} for ax in reports.values())
out = {"result": "AUTHENTICATED_EXACT_LOWER_BRIDGE",
       "receipt_sha256": sha256(raw).hexdigest(), "source_count": 4,
       "object_count": 4, "command_count": 10, "stream_count": 20,
       "named_theorem_count": 22, "axiom_reports": reports}
(HERE / "authenticated.json").write_text(json.dumps(out, indent=2) + "\n")
print(json.dumps({k: v for k, v in out.items() if k != "axiom_reports"}))
