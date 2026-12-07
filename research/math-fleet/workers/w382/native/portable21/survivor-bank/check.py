"""Original-kernel validation for complete physical survivor banks and the finite index."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
PORTABLE=HERE.parent
CURRENT=HERE.parents[2]
WORKER,PRIOR,EXE,BUILD,OUT,SUPPORT=map(lambda a:Path(a).resolve(),sys.argv[1:7])
STAGE=sys.argv[7]
ORIGINAL="b19bad39adbf8fed4b3cf31beb67b6dcad5273d0"
assert subprocess.check_output(["git","-C",SUPPORT,"rev-parse","HEAD"],text=True).strip()==ORIGINAL
SUPPLIER=SUPPORT/"research/math-fleet/workers/w382/census/opposed20/difference-trace/independent/mixed-front"
sys.path.insert(0,str(HERE))
sys.path.insert(0,str(CURRENT/"native/forty-with-fourteen-even/seed7576119"))
sys.path.insert(0,str(WORKER/"census"))
from bundles import Bundles
from assemble import original_words,joins
from project import VERSION,prepare
from fibre_archives import pack,restore

stock,original,digest,records=prepare(WORKER,PRIOR,EXE,BUILD,OUT,foundations=())
RUN=os.environ["GITHUB_RUN_ID"]
SHA=os.environ["GITHUB_SHA"]
bundles=Bundles(BUILD,OUT,RUN,SHA,VERSION,pack,restore)
WHOLE=PORTABLE/"whole-right"
NS="Erdos142Interval90.WholeRight."
words=original_words(SUPPLIER/"first-cut-33840/words.b64")

def module_from(path,name):
    spec=spec_from_file_location(name,path)
    mod=module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod

def build_file(path):
    shutil.copyfile(path,BUILD/path.name)
    stock.kernel(BUILD,path.stem)

def finish(modules,checks):
    axioms=stock.audit(BUILD,"AuditSurvivorBank",checks)
    receipt={"commit":SHA,"run":RUN,"stage":STAGE,"compiler":VERSION,"original_artifact":original["id"],
             "original_sha256":digest,"physical_input":ORIGINAL,"commands":records,"axioms":axioms,
             "inputs":bundles.imports,"objects_sha256":bundles.save(STAGE,modules),"modules":modules,"exit_status":0}
    (OUT/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")

if STAGE=="zdd":
    for path in (CURRENT/"native/outer-tail/lean/OuterTail14.lean",PORTABLE/"high-near/NearHypergraph.lean",
                 PORTABLE/"high-near/HighNearCore.lean",SUPPLIER/"capacity23/Width23Core.lean",
                 SUPPLIER/"left-zdd/PrefixCoverage.lean"):
        build_file(path)
    emit=module_from(SUPPLIER/"left-zdd/emit.py","zdd_emit")
    mods=[*emit.data_modules(BUILD),*emit.geometric_modules(BUILD),*emit.checked_pages(BUILD,439,440,1)]
    for name in mods:
        stock.kernel(BUILD,name)
    finish(["OuterTail14","NearHypergraph","HighNearCore","Width23Core","PrefixCoverage",*mods],
           [(mods[-1],"FourTermInterval.LeftZdd.range439_440"),("LeftZddCases","FourTermInterval.LeftZdd.covered")])
elif STAGE=="join":
    build_file(WHOLE/"WholeRight.lean")
    build_file(HERE/"BankIndex.lean")
    for stage in ["terminal","eleven",*(str(i).zfill(5) for i in range(0,33840,1024))]:
        bundles.fetch(stage)
    index=json.loads((HERE/"words/source.json").read_bytes())
    for m in [*index["modules"],"SurvivorIndex"]:
        build_file(HERE/"words"/(m+".lean"))
    mods=joins(BUILD,WHOLE,words)
    for m in mods:
        stock.kernel(BUILD,m)
    finish(["WholeRight","BankIndex",*index["modules"],"SurvivorIndex",*mods],
           [("SurvivorBankComplete",NS+"all_survivors_safe"),("SurvivorBankComplete",NS+"safe_of_indexed_survivor")])
else:
    build_file(WHOLE/"WholeRight.lean")
    if STAGE in ("terminal","eleven"):
        folder=WHOLE/STAGE
        prefix={"terminal":"WholeRight","eleven":"ElevenSite"}[STAGE]
    else:
        first=int(STAGE)
        assert first in range(0,33840,1024) and STAGE==f"{first:05}"
        folder=WHOLE/"survivors"/STAGE
        prefix="Survivor"+STAGE
        meta=json.loads((folder/"manifest.json").read_bytes())
        index=json.loads((folder/"index.json").read_bytes())
        prior=[w for w,_ in meta["origin"]["previouslyCovered"]]
        assert sorted(prior+index["lefts"])==words[first:min(first+1024,33840)]
    emitter=module_from(WHOLE/"pages.py","whole_pages")
    mods=emitter.generate(BUILD,folder,prefix)
    for m in mods:
        stock.kernel(BUILD,m)
    finish(mods,[(mods[-1],NS+prefix[0].lower()+prefix[1:]+"Cases_safe")])
