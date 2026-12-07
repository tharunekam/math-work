"""Verify the full 90-site physical tree for prefix 7576119."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from part import prove
from project import SOURCES, VERSION, prepare

worker, prior, exe, build, output = [Path(x).resolve() for x in sys.argv[1:]]
stock, meta, original_hash, records = prepare(worker,prior,exe,build,output)
sys.path.insert(0,str(HERE.parent/"bilateral"))
from kernel import verify as verify_bilateral
bilateral_error = None
try:
    verify_bilateral(stock,build,output,records,VERSION,original_hash)
except Exception as exc:
    bilateral_error = exc
    (output/"bilateral-error.txt").write_text(str(exc), encoding="utf-8")

plan_path = HERE / "seed7576119.json"
plan = json.loads(plan_path.read_bytes())
assert plan["parity_prefix"] == 7576119 and int(plan["fixed"]) == 23112313996565
chunks,pages,nodes = prove(plan,stock,build)
shutil.copyfile(HERE/"Seed7576119.lean",build/"Seed7576119.lean")
stock.kernel(build,"Seed7576119")
namespace = "Erdos142Interval90.WholeMask.Seed7576119"
exports = [("Seed7576119",namespace+"."+name) for name in ("upper39","attained39")]
exports.append(("InitialEven14","Erdos142Interval90.FourteenPrefixes.exact_prefixes"))
audit = stock.audit(build,"AuditSeed7576119",exports)
verified = {"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
            "original_archive":meta["id"],"original_archive_sha256":original_hash,"physical_inputs":SOURCES,
            "plan_sha256":sha256(plan_path.read_bytes()).hexdigest(),"prefix":7576119,"sharp_bound":39,
            "attainer":plan["attainer"],"nodes":nodes,"kernel_chunks":chunks,"kernel_pages":pages,
            "commands":records,"axioms":audit,"exit_status":0}
(output/"verified.json").write_text(json.dumps(verified,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:verified[k] for k in ("prefix","sharp_bound","nodes","kernel_chunks","axioms","exit_status")}))

if bilateral_error is not None:
    raise bilateral_error
