"""Check one exact catalogue and remove its completeness hypothesis from the physical obstruction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
worker=here.parents[1]
sys.path.insert(0,str(worker/"boundary"))
from check_positive_fibre_resolution import prepare, check_case
p=argparse.ArgumentParser(description=__doc__)
p.add_argument("build",type=Path)
p.add_argument("prior",type=Path)
p.add_argument("compiler",type=Path)
p.add_argument("core",type=int)
args=p.parse_args()
build=args.build.resolve()
build.mkdir(parents=True,exist_ok=True)
assert not any(build.iterdir())
stock,version=prepare(build,args.prior.resolve(),args.compiler.resolve())
table=json.loads((here/"physical.json").read_bytes())["left_counts"]
expected=next(row["left_words"] for row in table if row["core"]==args.core)
assert expected
case=check_case(build,stock,"c"+str(args.core),here/"data")
assert case["core"]==args.core and case["demand"]==20 and case["completions"]==expected

# Reuse objects produced by this build. Recursively compile the few extra
# local imports, including TruthSelections if it was absent from the first closure.
folders = [here, worker/"census/sharp-fibres", worker/"lean", worker/"boundary", worker/"census",
           worker/"census/balanced21/border-kernel"]
def compile_extra(module):
    if module == "Std" or (build/(module+".olean")).is_file():
        return
    path = build/(module+".lean")
    if module in stock.BASE:
        _, source = stock.pinned_input(module, args.prior.resolve())
    else:
        candidates = [folder/path.name for folder in folders if (folder/path.name).is_file()]
        assert candidates, module
        source = candidates[0].read_bytes()
        assert all(p.read_bytes()==source for p in candidates), module
    if path.exists():
        assert path.read_bytes()==source, module
    else:
        path.write_bytes(source)
    for dep in stock.imports(path):
        compile_extra(dep)
    stock.kernel(build,module)
    print("W382_SHARP_KERNEL "+json.dumps({"module":module,
          "source_sha256":hashlib.sha256(source).hexdigest(),
          "object_sha256":hashlib.sha256(path.with_suffix(".olean").read_bytes()).hexdigest(),
          "exit_status":0}), flush=True)


core=str(args.core)
lookup="MidpointCore"+core
compile_extra(lookup)
module="MidpointExcluded"+core
ns="Erdos142Interval90.MidpointEight.Proved"+core
lines=["import "+case["module"],"import "+lookup,"","namespace "+ns,
       "open FourTermInterval Erdos142Interval90.CentralFibre",
       "theorem excluded {s : Nat → Bool} (free : Free s 90)",
       "    (back : RightContains s "+core+") (left : 20 ≤ count s 0 45)",
       "    (right : 20 ≤ count s 45 45) : False :=",
       "  Erdos142Interval90.MidpointEight.C"+core+".excluded "+case["namespace"]+
       ".alternatives free back left right","end "+ns,""]
(build/(module+".lean")).write_text("\n".join(lines),encoding="utf-8",newline="\n")
stock.kernel(build,module)
targets=[(case["module"],case["namespace"]+".alternatives"),(module,ns+".excluded")]
report={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
        "core":args.core,"catalogue":case,"module":module,"namespace":ns,
        "axioms":stock.audit(build,module+"Audit",targets),"exit_status":0}
assert set(report["axioms"])=={n for _,n in targets}
(build/(module+"-receipt.json")).write_text(json.dumps(report,indent=2)+"\n")
print("W382_MIDPOINT_EXCLUDED "+json.dumps(report),flush=True)
