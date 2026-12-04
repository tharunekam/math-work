from pathlib import Path
import hashlib
import json
import re

here = Path(__file__).resolve().parent
problem = "Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
module = "R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1"
parts = [
    "BitWindowSound", "LaneGeometry", "PropagationSound", "Green14Search",
    "Green14Endpoint", "RankData", "RankPicker", "Green14Full",
]
source = [f"import OMAReductions.{module}", "import Mathlib", ""]
inputs = {}
for part in parts:
    raw = (here / f"{part}.lean").read_text()
    inputs[part] = hashlib.sha256(raw.encode()).hexdigest()
    lines = raw.splitlines()
    while lines and (not lines[0].strip() or lines[0].startswith("import ")):
        lines.pop(0)
    source.extend(lines + [""])
source += [f"theorem OMA.solution : OMA.{module}.H1 := by",
           "  exact Green14Search.canonicalChild", ""]
text = "\n".join(source)
assert len(text.encode()) <= 524288
assert text.count("theorem OMA.solution") == 1
assert '"' not in text
assert not re.search(r"(?m)^\s*#|\b(sorryAx|sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|opaque)\b", text)
path = here / "submission" / "proofs" / (problem + ".lean")
path.parent.mkdir(parents=True, exist_ok=True)
path.write_text(text)
receipt = {
    "target": problem, "required_declaration": f"OMA.{module}.H1",
    "source_file": str(path.relative_to(here)),
    "bytes": len(text.encode()), "sha256": hashlib.sha256(text.encode()).hexdigest(),
    "input_module_sha256": inputs,
    "scope": "Local structural preflight only. Requires pinned Lean compilation and official checker.",
    "kernel_verdict": None, "official_verdict": None,
}
(here / "submission" / "preflight.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(receipt["bytes"], receipt["sha256"])
