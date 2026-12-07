"""Check and join the four physical right-footprint weights with the pinned stock kernel."""
from hashlib import sha256
from importlib.util import spec_from_file_location,module_from_spec
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from zipfile import ZipFile

HERE=Path(__file__).resolve().parent
CURRENT=HERE.parents[2]
PORTABLE=CURRENT/"native/portable21"
ORIGIN,PRIOR,EXE,BUILD,OUT,SUPPORT=map(lambda x:Path(x).resolve(),sys.argv[1:7])
STAGE=sys.argv[7]
SUPPORT_SHA="0d30a15ecb95423360fe8f007227c13343732fcf"
SUPPORT_ROOT=SUPPORT/"research/math-fleet/workers/w382/census/opposed20/difference-trace/independent/mixed-front/right-footprint"
assert subprocess.check_output(["git","-C",SUPPORT,"rev-parse","HEAD"],text=True).strip()==SUPPORT_SHA
sys.path.insert(0,str(CURRENT/"native/forty-with-fourteen-even/seed7576119"))
sys.path.insert(0,str(ORIGIN/"census"))
from fibre_archives import pack,restore
from project import VERSION,prepare

stock,base,original_sha,records=prepare(ORIGIN,PRIOR,EXE,BUILD,OUT,foundations=())
RUN=os.environ["GITHUB_RUN_ID"]
SHA=os.environ["GITHUB_SHA"]
SHARDS=12
BASE={"commit":SHA,"run":RUN,"compiler":VERSION,"support":SUPPORT_SHA,"exit_status":0}
restored=[]

def load_py(name,source):
    spec=spec_from_file_location(name,source)
    module=module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def build_file(path):
    shutil.copyfile(path,BUILD/path.name)
    stock.kernel(BUILD,path.stem)

def api(endpoint):
    return subprocess.check_output(["gh","api","repos/tharunekam/math-work/actions/"+endpoint])

def dependency(kind):
    group="right-footprint-"+kind+"-"+RUN
    arts=json.loads(api(f"runs/{RUN}/artifacts?per_page=100"))["artifacts"]
    matches=[x for x in arts if x["name"]==group and not x["expired"]]
    assert len(matches)==1,(group,[x["name"] for x in arts])
    item=json.loads(api(f'artifacts/{matches[0]["id"]}'))
    assert str(item["workflow_run"]["id"])==RUN and item["workflow_run"]["head_sha"]==SHA
    raw=api(f'artifacts/{item["id"]}/zip')
    digest=sha256(raw).hexdigest()
    assert len(raw)==item["size_in_bytes"] and item["digest"]=="sha256:"+digest
    with ZipFile(BytesIO(raw)) as outer:
        assert outer.testzip() is None
        choices=[n for n in outer.namelist() if Path(n).name=="objects.zip"]
        assert len(choices)==1
        data=outer.read(choices[0])
    src=OUT.parent/("import-"+kind+".zip")
    src.write_bytes(data)
    meta=restore(src,BUILD,{**BASE,"kind":kind})
    src.unlink()
    restored.append({"kind":kind,"artifact":item["id"],"archive_sha256":digest,
                     "objects_sha256":sha256(data).hexdigest()})
    return meta

def export(modules,checks):
    axioms=stock.audit(BUILD,"AuditRightRoute",checks)
    files=[p for name in modules for p in BUILD.glob(name+".*") if
           p.name==name+".lean" or p.name==name+".olean" or p.name.startswith(name+".olean.")]
    for name in modules:
        assert (BUILD/(name+".lean")) in files and (BUILD/(name+".olean")) in files
    receipt={**BASE,"kind":STAGE,"provider_artifact":base["id"],"provider_sha256":original_sha,
             "dependencies":restored,"commands":records,"axioms":axioms,"modules":modules}
    receipt["objects_sha256"]=pack(OUT/"objects.zip",files,{**BASE,"kind":STAGE,"modules":modules})
    (OUT/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")

def far_foundation():
    build_file(PORTABLE/"terminal-far/TerminalFar.lean")
    build_file(SUPPORT_ROOT/"far-proof/CoreFar.lean")

def high_foundation():
    build_file(CURRENT/"native/outer-tail/lean/OuterTail14.lean")
    build_file(PORTABLE/"high-near/NearHypergraph.lean")
    build_file(PORTABLE/"high-near/HighNearCore.lean")

def common():
    far_foundation()
    high_foundation()
    build_file(PORTABLE/"concrete-positive/Positive22.lean")
    build_file(SUPPORT_ROOT/"RightRouting.lean")

far=load_py("footprint_far_pages",SUPPORT_ROOT/"far-proof/pages.py")
ns="Erdos142Interval90.RightFootprint."
if STAGE.startswith("far") and STAGE!="farjoin":
    shard=int(STAGE[3:])
    assert 0<=shard<SHARDS
    far_foundation()
    all_pages=far.generate(BUILD)[:-1]
    chunk=all_pages[len(all_pages)*shard//SHARDS:len(all_pages)*(shard+1)//SHARDS]
    for m in chunk:
        stock.kernel(BUILD,m)
    audits=[(m,ns+"corePage"+m.removeprefix("CoreFarPage")+"_bounds") for m in chunk]
    export(chunk,audits)
elif STAGE=="farjoin":
    far_foundation()
    expected=far.generate(BUILD)
    modules=[]
    for i in range(SHARDS):
        modules+=dependency(f"far{i:02}")["modules"]
    assert modules==expected[:-1]
    stock.kernel(BUILD,expected[-1])
    export(expected,[(expected[-1],ns+"all_physical_core_bounds")])
elif STAGE.startswith("near"):
    k=int(STAGE[4:])
    assert 6<=k<=9
    common()
    dependency("farjoin")
    near=load_py("footprint_near_pages",SUPPORT_ROOT/"near-proof/emit.py")
    positive=near.masks(PORTABLE/"footprint20/decision.b64")
    coords=near.core_coordinates()
    manifest=json.loads((SUPPORT_ROOT/"near-proof/manifest.json").read_bytes())
    goal=next(g for g in manifest["goals"] if g["near"]==k)
    mods=[near.rules(BUILD,k,positive,coords),*near.generate(BUILD,k,goal)]
    for m in mods:
        stock.kernel(BUILD,m)
    export(mods,[(mods[-1],ns+f"Weight{k}.routes")])
elif STAGE=="width":
    folder=SUPPORT_ROOT.parent/"capacity23"
    build_file(folder/"Width23Core.lean")
    emitter=load_py("footprint_width23",folder/"emit.py")
    mods=emitter.generate(BUILD)
    for m in mods:
        stock.kernel(BUILD,m)
    exported=[("ExactWidth23","FourTermInterval.MaskCapacity.Width23.upper")]
    hard=json.loads((folder/"receipt.json").read_bytes())["rounds"][2]["hard"]
    exported.extend(("ExactWidth23Hard","FourTermInterval.MaskCapacity.Width23.hard"+str(w)) for w,_,_ in hard)
    export(["Width23Core",*mods],exported)
elif STAGE=="join":
    common()
    dependency("farjoin")
    for k in range(6,10):
        dependency("near"+str(k))
    high=load_py("footprint_high_pages",PORTABLE/"high-near/pages.py")
    high.make_rules(BUILD)
    stock.kernel(BUILD,"HighNearRules")
    build_file(PORTABLE/"high-near/HighNearSemantics.lean")
    build_file(PORTABLE/"concrete-positive/HighNearPositive.lean")
    high_mods=high.generate(BUILD)
    for m in high_mods:
        stock.kernel(BUILD,m)
    build_file(SUPPORT_ROOT/"near-proof/RightFootprintComplete.lean")
    dependency("width")
    build_file(PORTABLE/"concrete-positive/PositivePhysical.lean")
    build_file(PORTABLE/"whole-right/WholeRight.lean")
    build_file(PORTABLE/"concrete-positive/MixedFront.lean")
    build_file(PORTABLE/"whole-right/PopulationTwentyOne.lean")
    build_file(HERE/"PhysicalRightRoute.lean")
    decl=ns+"right_twenty_has_positive"
    export(["OuterTail14","NearHypergraph","HighNearCore","HighNearRules","HighNearSemantics",
            "HighNearPositive","Positive22","TerminalFar","CoreFar","RightRouting",
            *high_mods,"RightFootprintComplete","PositivePhysical","WholeRight","MixedFront","PopulationTwentyOne",
            "PhysicalRightRoute"],[("RightFootprintComplete",decl),
            ("PhysicalRightRoute","Erdos142Interval90.MixedFront.population21_of_finite_left_route")])
else:
    raise ValueError(STAGE)
