"""Check the physical footprint transfer and both crossing capacity cuts in stock Lean."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"forty-with-fourteen-even"/"seed7576119"))
from project import VERSION, prepare

worker,prior,exe,build,output=[Path(a).resolve() for a in sys.argv[1:]]
stock,meta,original_hash,records=prepare(worker,prior,exe,build,output,foundations=())
sources=[HERE/"Positive22.lean",HERE/"PositivePhysical.lean",HERE.parent/"whole-right"/"WholeRight.lean",
         HERE/"MixedFront.lean"]
for source in sources:
    shutil.copyfile(source,build/source.name)
    stock.kernel(build,source.stem)
names=[("Positive22","FourTermInterval.Positive22.all_permitted_members"),
       ("PositivePhysical","FourTermInterval.PositivePhysical.certified_left_upper"),
       ("MixedFront","Erdos142Interval90.MixedFront.bank_or_cuts")]
axioms=stock.audit(build,"AuditMixedFront",names)
receipt={"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
         "original_artifact":meta["id"],"original_sha256":original_hash,
         "sources":{p.name:sha256(p.read_bytes()).hexdigest() for p in sources},
         "commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
