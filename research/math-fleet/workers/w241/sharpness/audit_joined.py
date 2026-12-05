"""Check the actual Lean axiom report of each requested declaration."""
from pathlib import Path
import re
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
lines = Path(sys.argv[1]).read_text().splitlines()
if any("sorryAx" in line or "declaration uses 'sorry'" in line or "error:" in line for line in lines):
    raise ValueError("undeclared or rejected dependency")
for declaration in sys.argv[2:]:
    name = "'" + declaration + "'"
    if name + " does not depend on any axioms" in lines:
        continue
    reports = [re.fullmatch(re.escape(name) + r" depends on axioms: \[([^\]]*)\]", line) for line in lines]
    matches = [r.group(1) for r in reports if r is not None]
    if len(matches) != 1 or set(map(str.strip, matches[0].split(","))) - ALLOWED:
        raise ValueError("missing or unsupported axiom report for " + name)
