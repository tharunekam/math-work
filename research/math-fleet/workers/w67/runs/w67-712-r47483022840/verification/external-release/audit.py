"""Separate a successful elaboration from the project's transitive axiom requirement."""
import json
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
def check(path, name):
    trace = (out / path).read_text()
    match = re.search(re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", trace, re.S)
    if match:
        return sorted(x.strip() for x in match[1].split(",") if x.strip())
    if re.search(re.escape(name) + r"' does not depend on any axioms", trace):
        return []
    raise ValueError("missing actual axiom report for " + name)

audit = {name: check("bridge.log", name) for name in
         ("published_majorant", "edge_mean", "disjoint_mean", "common_mean")}
if sys.argv[2] == "target":
    for theorem in ("registered_clique", "registered_extremum", "registered_limit"):
        audit[theorem] = check("endpoint.log", theorem)
permitted = {"propext", "Classical.choice", "Quot.sound"}
extra = sorted(set().union(*(set(row) for row in audit.values())) - permitted)
result = {"lane": sys.argv[2], "elaboration_exit": 0, "axioms": audit, "additional_axioms": extra,
          "eligible_on_this_toolchain": not extra and sys.argv[2] == "target"}
(out / "axiom-audit.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result))
if sys.argv[2] == "target" and extra:
    sys.exit(1)
