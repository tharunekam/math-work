"""Reject unapproved axioms or explicit proof holes in W50 research modules."""
import re
import sys
from pathlib import Path

source = Path(sys.argv[1])
output = Path(sys.argv[2]).read_text(encoding="utf-8")
forbidden = re.compile(r"\b(?:sorry|admit|sorryAx|native_decide|axiom)\b")
if forbidden.search(source.read_text(encoding="utf-8")):
    sys.exit(f"{source}: forbidden proof command in research source")
if "declaration uses `sorry`" in output or "sorryAx" in output:
    sys.exit(f"{source}: proof hole reported by Lean")
allowed = {"propext", "Classical.choice", "Quot.sound"}
markers = list(re.finditer(r"depends on axioms:", output))
for marker in markers:
    match = re.match(r"\s*\[([^\[\]]*)\]", output[marker.end():])
    if match is None:
        sys.exit(f"{source}: incomplete axiom audit")
    actual = {item.strip() for item in match.group(1).split(",") if item.strip()}
    if actual - allowed:
        sys.exit(f"{source}: unapproved axiom set {sorted(actual - allowed)}")
print(f"Axiom audit passed for {source.name}")
