"""Verify each bounded decision page and the joined bank with the pinned ordinary kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(HERE.parents[1]/"forty-with-fourteen-even"/"seed7576119"))
from project import VERSION,prepare
from pages import NS,generate

worker,prior,exe,build,output=[Path(a).resolve() for a in sys.argv[1:6]]
mode=sys.argv[6]
prefix={"terminal":"WholeRight","eleven":"ElevenSite"}[mode]
source=HERE/mode
meta=json.loads((source/"manifest.json").read_bytes())
stock,base,original_hash,records=prepare(worker,prior,exe,build,output,foundations=())
shutil.copyfile(HERE/"WholeRight.lean",build/"WholeRight.lean")
stock.kernel(build,"WholeRight")
mods=generate(build,source,prefix)
for mod in mods:
    stock.kernel(build,mod)
decl=NS+"."+prefix[0].lower()+prefix[1:]+"Cases_safe"
axioms=stock.audit(build,"AuditWholeRight",[("WholeRight",NS+".safe_of_covered"),(prefix+"Results",decl)])
receipt={"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":VERSION,
         "original_artifact":base["id"],"original_sha256":original_hash,
         "manifest_sha256":sha256((source/"manifest.json").read_bytes()).hexdigest(),
         "roots":meta["replay"]["roots"],"nodes":meta["replay"]["nodes"],"declaration":decl,
         "commands":records,"axioms":axioms,"exit_status":0}
(output/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
