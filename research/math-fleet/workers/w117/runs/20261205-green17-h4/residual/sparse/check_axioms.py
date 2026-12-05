"""Require an explicit #print axioms report and allow any subset of the standard three."""
import re
import sys
from pathlib import Path

report=Path(sys.argv[1]).read_text()
name=sys.argv[2]
matches=[l for l in report.splitlines() if re.search(r"(?:^|\.)"+re.escape(name)+r"' ",l)]
if len(matches)!=1:
    raise ValueError(f"expected one axiom report for {name}: {matches}")
line=matches[0]
if "does not depend on any axioms" in line:
    sys.exit(0)
match=re.search(r"depends on axioms: \[([^\]]*)\]\s*$",line)
if match is None:
    raise ValueError(f"unexpected axiom report: {line}")
used={a.strip() for a in match.group(1).split(",") if a.strip()}
if used-{"propext","Classical.choice","Quot.sound"}:
    raise ValueError(f"unapproved axiom: {used}")
