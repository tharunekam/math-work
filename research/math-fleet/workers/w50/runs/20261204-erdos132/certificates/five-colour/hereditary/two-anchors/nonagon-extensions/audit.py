from pathlib import Path
import re
text = Path("kernel.txt").read_text(encoding="utf-8-sig")
source = Path("NonagonCandidateGraph.lean").read_text(encoding="utf8")
required = set(re.findall(r"^#print axioms ([\w.]+)", source, re.M))
reports = dict(re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text))
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert "4.33.1" in text and "819816b2e0a3" in text
assert "sorryAx" not in text and "error:" not in text
assert set(reports) == required
for axioms in reports.values():
    assert set(filter(None, (a.strip() for a in axioms.split(",")))) <= allowed
