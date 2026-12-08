"""Emit Mathlib roots needed by the pinned PNT closure and the four analytic modules."""
import json
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
manifest = json.loads((here / "sources.json").read_text())
pnt = Path(sys.argv[1]).resolve()
files = [pnt / (name.replace(".", "/") + ".lean")
         for name in manifest["providers"]["pnt"]["closure"]]
files.extend(sorted((here / "Applications").glob("*.lean")))
imports = set()
for source in files:
    imports.update(re.findall(r"^(?:public )?import (Mathlib(?:\.[\w]+)*)$", source.read_text(), re.MULTILINE))
print("\n".join(sorted(imports)))
