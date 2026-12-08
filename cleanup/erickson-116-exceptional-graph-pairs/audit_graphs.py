"""Check every graph exclusion, its exact type and its original native axiom report."""
from hashlib import sha256
from pathlib import Path
import json
import re

result = Path("result")
inputs = json.loads((result / "input.json").read_bytes())
state = json.loads((result / "module-results.json").read_bytes())
rows = json.loads(Path("witnesses/research/math-fleet/workers/w842/support/balanced-low-targets/witnesses.json").read_bytes())["graphs"]
audit = (result / "sources/Audit.lean").read_text()
expected = {"EricksonExceptionalGraphs.graph_exclusions"}
for m, c, *_ in rows:
    decl = f"EricksonExceptionalGraphs.avoid_{c}_{m}"
    if f"example : ¬ P {c} {m} := {decl}\n" not in audit:
        raise ValueError(f"missing exact type for {decl}")
    expected.add(decl)
for row in inputs["modules"]:
    name = row["name"]
    native = state[name]
    source = (result / "sources" / (name + ".lean")).read_bytes()
    if native["exit"] != 0 or native["status"] != "passed" or not native["object_sha256"]:
        raise ValueError(f"module failed: {name}")
    if sha256(source).hexdigest() != native["source_sha256"] or native["source_sha256"] != row["sha256"]:
        raise ValueError(f"digest mismatch: {name}")
log = (result / "fresh-audit.txt").read_bytes()
reports = re.findall(r"'(EricksonExceptionalGraphs\.[\w]+)' depends on axioms: \[([^\]]*)\]", log.decode())
if {d for d, _ in reports} != expected or len(reports) != 117:
    raise ValueError("fresh import did not report all 116 pair proofs and the combined theorem")
for name, text in reports:
    if set(text.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise ValueError(f"unexpected axiom in {name}: {text}")
(result / "verdict.json").write_text(json.dumps({
    "verdict": "accepted", "scope": "116 exceptional finite Erickson graph pairs",
    "theorem": "EricksonExceptionalGraphs.graph_exclusions", "rows": len(rows),
    "prefixes": inputs["graphs"]["prefixes"], "commit": inputs["commit"],
    "fresh_stdout_sha256": sha256(log).hexdigest(), "axioms": dict(reports),
}, indent=2) + "\n")
