"""Check the eight mandatory sites and the 23,025-node right-half proof."""
import json
import os
from pathlib import Path
import shutil
import sys
from hashlib import sha256

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1]/"forty-with-fourteen-even"/"seed7576119"))
from project import VERSION, prepare
from right_parts import prove

worker,prior,exe,build,output=[Path(a).resolve() for a in sys.argv[1:]]
stock,meta,original_hash,records=prepare(worker,prior,exe,build,output,foundations=())
shutil.copyfile(HERE/"EightSiteKernel.lean",build/"EightSiteKernel.lean")
stock.kernel(build,"EightSiteKernel")
plan=HERE/"certificate.json"
chunks,pages,nodes=prove(json.loads(plan.read_bytes()),stock,build)
shutil.copyfile(HERE/"EightSiteResults.lean",build/"EightSiteResults.lean")
stock.kernel(build,"EightSiteResults")
ns="Erdos142Interval90.EightSite."
exports=[("EightSiteResults",ns+s) for s in ("sharp_upper","attained","every_site_needed")]
axioms=stock.audit(build,"AuditEightSite",exports)
receipt={"compiler":VERSION,"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
         "original_archive_sha256":original_hash,"original_artifact":meta["id"],"source_sha256":sha256(plan.read_bytes()).hexdigest(),
         "chunks":chunks,"pages":pages,"nodes":nodes,"commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
