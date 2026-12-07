"""Check the canonical-toolchain calibration independently from the high-near routing theorem."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1]/"forty-with-fourteen-even"/"seed7576119"))
from project import VERSION, prepare
from pages import make_rules, generate

worker,prior,exe,build,output,calibration = [Path(a).resolve() for a in sys.argv[1:]]
stock,meta,original,records = prepare(worker,prior,exe,build,output,foundations=())

def build_file(where,name):
    shutil.copyfile(where/(name+".lean"),build/(name+".lean"))
    stock.kernel(build,name)

def save(name,first,exports):
    axioms = stock.audit(build,"Audit"+name,exports)
    receipt={"compiler":VERSION,"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
             "original_artifact":meta["id"],"original_sha256":original,
             "calibration_commit":"9386a82251693e7bb6125b36837735e5fdce152f",
             "commands":records[first:],"axioms":axioms,"exit_status":0}
    (output/(name+"-verified.json")).write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")

failures={}
try:
    first=len(records)
    for name in ("DirectTwelve","ImplicitTwelve","ImplicitTwelvePilot"):
        build_file(calibration,name)
    save("TwelveCalibration",first,[("DirectTwelve","Erdos142Interval90.DirectTwelve.upper"),
         ("ImplicitTwelve","Erdos142Interval90.ImplicitTwelve.checked"),
         ("ImplicitTwelvePilot","Erdos142Interval90.ImplicitTwelve.pilot")])
except Exception as error:
    failures["TwelveCalibration"]=str(error)
    print(error,flush=True)

try:
    first=len(records)
    build_file(HERE.parents[1]/"outer-tail"/"lean","OuterTail14")
    build_file(HERE,"NearHypergraph")
    build_file(HERE,"HighNearCore")
    make_rules(build)
    stock.kernel(build,"HighNearRules")
    build_file(HERE,"HighNearSemantics")
    for module in generate(build):
        stock.kernel(build,module)
    n="FourTermInterval.HighNear."
    save("HighNear",first,[("NearHypergraph","FourTermInterval.NearHypergraph.root"),
         ("HighNearCore",n+"twenty_needs_six"),("HighNearSemantics",n+"realizes"),
         ("HighNearResults",n+"high_near")])
except Exception as error:
    failures["HighNear"]=str(error)
    print(error,flush=True)

if failures:
    raise SystemExit(json.dumps(failures,indent=2))
