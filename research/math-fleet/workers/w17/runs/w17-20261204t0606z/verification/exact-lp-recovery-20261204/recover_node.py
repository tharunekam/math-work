import json
from pathlib import Path
from fractions import Fraction as F
from exact_lp_recovery import exact_lp_recovery
p=Path(__file__).resolve().parent
d=json.loads((p/"node1720-input.json").read_text())
read=lambda r:([F(x) for x in r["coefficients"]],F(r["bound"]))
x,info,cert=exact_lp_recovery([read(r) for r in d["selected"]],[read(r) for r in d["equalities"]])
print(json.dumps({"node":d["node"],"model":list(map(str,x)) if x else None,"info":info,"certificate":cert},indent=2))
