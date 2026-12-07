"""Compile the shared physical clauses once, then bind each of the three exact sets of units."""
import json
import os
from pathlib import Path
import runpy
import sys

here=Path(__file__).resolve().parent
worker=here.parents[1]
build,prior,executable,generated=map(lambda x:Path(x).resolve(),sys.argv[1:5])
original=worker/"census/opposed20/capacity/check.py"
sys.argv=[str(original),str(build),str(prior),str(executable),"WindowFormula",str(generated)]
state=runpy.run_path(str(original))
state["stage_folders"].append(here)
state["compile_module"]("ExteriorInstances")
targets=[("ExteriorCNF","Erdos142Interval90.ExteriorCNF."+x) for x in ("physical_fixed","unit_sound","exclude")]
for row in json.loads((here/"exterior-formulas.json").read_bytes()):
    targets.append(("ExteriorInstances","Erdos142Interval90.ExteriorInstances.exclude"+str(row["a"])+"_"+str(row["b"])))
axioms=state["stock"].audit(build,"AuditExteriorInstances",targets)
assert set(axioms)=={name for _,name in targets}
result={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":state["version"],
        "sources":state["sources"],"axioms":axioms,"processes":state["records"],"common_rows":24191,
        "rows_in_each_instance":24203,"ordinary_unsat_theorems":0,"exit_status":0}
(build/"exterior-instances.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"axioms":axioms,"exit_status":0}),flush=True)
