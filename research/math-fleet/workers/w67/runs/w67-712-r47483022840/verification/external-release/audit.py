"""Separate a successful elaboration from the project's transitive axiom requirement."""
import json
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
trace = (out / "bridge.log").read_text()
match = re.search(r"published_majorant' depends on axioms:\s*\[([^\]]*)\]", trace, re.S)
if not match:
    raise ValueError("missing transitive axiom report for published_majorant")
axioms = sorted(x.strip() for x in match[1].split(",") if x.strip())
extra = sorted(set(axioms) - {"propext", "Classical.choice", "Quot.sound"})
result = {"lane": sys.argv[2], "elaboration_exit": 0, "axioms": axioms, "additional_axioms": extra,
          "eligible_on_this_toolchain": not extra and sys.argv[2] == "target"}
(out / "axiom-audit.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result))
if sys.argv[2] == "target" and extra:
    sys.exit(1)
