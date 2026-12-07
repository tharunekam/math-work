"""Build the W382 mixed-routing foundation, one of 127 exact ranges, or their certified join."""
from base64 import b64decode
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORKER, ORIGIN, PRIOR, EXE, BUILD, OUT, SUPPORT = (Path(s).resolve() for s in sys.argv[1:8])
STAGE, BLOCK = sys.argv[8], int(sys.argv[9])
if BLOCK not in (128,256):
    raise ValueError("The verified stock page choices are 128 and 256 physical words.")
PAGE = 1024
SUPPORT_SHA = "95ed3cf980037108838ab51b94388c3100af737d"
WORKER_SHA = "9ef694dddbb0694de7a4c8e8af4e51e79a2ecb83"
REL = "research/math-fleet/workers/w382/census/opposed20/difference-trace/independent/mixed-front"
MIX = SUPPORT / REL
ZDD = MIX / "left-zdd"
COVER = ZDD / "mixed-seed-cover"
PORTABLE = WORKER / "native/portable21"
RUN, COMMIT = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_SHA"]


def git(folder, *args):
    return subprocess.check_output(["git","-C",folder,*args],text=True).strip()


def check_file(path, expected):
    body=path.read_bytes()
    assert sha256(body).hexdigest()==expected, path
    return body


assert git(WORKER,"rev-parse","HEAD")==WORKER_SHA
assert git(SUPPORT,"rev-parse","HEAD")==SUPPORT_SHA
assert git(SUPPORT,"rev-parse","HEAD:"+REL+"/left-zdd/mixed-seed-cover/output")=="591cbe59ea39bffe528b3f676e177fca768b96e2"
assert git(SUPPORT,"rev-parse","HEAD:"+REL+"/left-zdd/mixed-seed-cover/audit")=="50342a07b6300777428a49837ad37210b387bc57"
index=json.loads(check_file(COVER/"complete.json","ad86d823968adaf2fadc0edc96f8d3306e122e2e8f5ae4556fa19e112f43a4a7"))
audit=json.loads(check_file(COVER/"audit/complete.json","3fa2355c02421f2f492d0d08777823b782ac3d7ac666fb59ac492aacddbc3e67"))
assert index["parts"]==audit["parts"]==127 and index["hi"]==audit["hi"]==8281508
assert index["sha256"]==audit["source_packet_sha256"]=="a38c15941395ac288898cccfa6e09e8c2aeac63e1f84ff68c44e05b8c00e67ea"
assert index["counts"]["closed"]==audit["totals"]["shared_cuts"]==2355942
assert audit["totals"]["bank_words"]+audit["totals"]["mixed_words"]==8281508

sys.path.insert(0,str(WORKER/"native/forty-with-fourteen-even/seed7576119"))
sys.path.insert(0,str(ORIGIN/"census"))
sys.path.insert(0,str(HERE))
from project import VERSION, prepare
from fibre_archives import pack, restore
from archives import Objects

stock, provider, provider_digest, commands = prepare(ORIGIN,PRIOR,EXE,BUILD,OUT,foundations=())
exchange=Objects(BUILD,BUILD.parent,pack,restore)
META={"run":RUN,"commit":COMMIT,"support":SUPPORT_SHA,"worker_sources":WORKER_SHA,
      "compiler":VERSION,"block":BLOCK,"page":PAGE,"exit_status":0}
ns="FourTermInterval.LeftZdd."
emitter=[]
packet=None
cache=[]


def load_py(key,path):
    spec=spec_from_file_location(key,path)
    interface=module_from_spec(spec)
    spec.loader.exec_module(interface)
    return interface


def own(kind):
    return exchange.take(f"mixed-left-{kind}-{RUN}",{**META,"kind":kind})


def native_receipt(j):
    lo,hi,n,size,digest=index["packets"][j]
    assert lo==65536*j and hi==min(8281508,lo+65536)
    stem=COVER/"output"/f"{lo:07}"
    raw=b64decode(stem.with_suffix(".b64").read_text().strip(),validate=True)
    meta=json.loads(stem.with_suffix(".json").read_bytes())
    separate=json.loads((COVER/"audit"/f"{lo:07}.json").read_bytes())
    assert len(raw)==size==meta["byte_length"] and sha256(raw).hexdigest()==digest==meta["sha256"]==separate["plan_sha256"]
    assert (lo,hi,n)==(meta["lo"],meta["hi"],meta["nodes"])==(separate["lo"],separate["hi"],separate["tags"])
    assert separate["shared_cuts"]==meta["counts"]["closed"]
    assert separate["bank_words"]==meta["counts"]["bank"]
    assert separate["mixed_words"]+separate["bank_words"]==hi-lo
    return {"ordinal_range":[lo,hi],"tags":n,"bytes":size,"sha256":digest,
            "bank":separate["bank_words"],"mixed":separate["mixed_words"],"cuts":separate["shared_cuts"]}


def generate(args):
    command=[sys.executable,"-I",str(COVER/"emit.py"),str(BUILD),*args]
    result=subprocess.run(command,capture_output=True,text=True)
    (OUT/"emitter.log").write_text(result.stdout+result.stderr,encoding="utf8")
    result.check_returncode()
    emitter.append(command)
    return [line.strip() for line in result.stdout.splitlines() if line.strip()]


def add_source(catalogue,path):
    if path.stem in catalogue and catalogue[path.stem].read_bytes()!=path.read_bytes():
        raise ValueError("Conflicting source "+path.stem)
    catalogue[path.stem]=path


def core():
    generated=BUILD.parent/"mixed-generated"
    generated.mkdir()
    left=load_py("left_pages",ZDD/"emit.py")
    width=load_py("width_pages",MIX/"capacity23/emit.py")
    left_names=left.data_modules(generated)
    width_names=width.generate(generated)
    assert len(left_names)==366 and len(width_names)==258
    width_names=[n for n in width_names if n!="ExactWidth23Hard"]
    known={}
    for n in [*left_names,*width_names]:
        add_source(known,generated/(n+".lean"))
    for p in [MIX/"capacity23/Width23Core.lean",ZDD/"MixedZddRoute.lean",COVER/"MixedPlan.lean",COVER/"MixedRowPlan.lean",
              PORTABLE/"concrete-positive/Positive22.lean",PORTABLE/"concrete-positive/PositivePhysical.lean",
              PORTABLE/"whole-right/WholeRight.lean",PORTABLE/"concrete-positive/MixedFront.lean",
              PORTABLE/"physical-rules/PositiveRules.lean",PORTABLE/"physical-rules/FourHundredRows.lean",
              PORTABLE/"physical-rules/RowMixedFront.lean",*(PORTABLE/"survivor-bank/words").glob("*.lean")]:
        add_source(known,p)
    old_prefix={"run":"47945590065","commit":WORKER_SHA,"support":SUPPORT_SHA,"compiler":VERSION,"exit_status":0,"kind":"core"}
    old_width={"run":"47937852713","commit":"133c3d355f7aea179f78c7665753e81dc26554d7",
               "support":"0d30a15ecb95423360fe8f007227c13343732fcf","compiler":VERSION,"exit_status":0,"kind":"width"}
    reused=set()
    for label,expected,keep in [("left-prefix-core",old_prefix,set(left_names)),
                               ("right-footprint-width",old_width,{"Width23Core",*width_names})]:
        imported=exchange.take(label+"-"+expected["run"],expected,allowed=keep,optional=True)
        reused.update(imported)
        cache.append({"kind":label,"available":bool(imported),"selected":len(imported)})
    needed=[]
    active=set()
    seen=set()
    def visit(name):
        if name in seen or name=="Std":
            return
        if name in active:
            raise ValueError("Cyclic source at "+name)
        if name not in known and (BUILD/(name+".olean")).is_file():
            return
        if name not in known:
            original_paths=[ORIGIN/p for p in ("census/physical-checked","census","boundary","near45","lean","extrema","affine","unit","joins","halves","forest")]
            local=next((p/(name+".lean") for p in original_paths if (p/(name+".lean")).is_file()),None)
            if local is None:
                raise ValueError("Missing immutable module "+name)
            known[name]=local
        active.add(name)
        target=BUILD/(name+".lean")
        source=known[name]
        if target.exists():
            assert target.read_bytes()==source.read_bytes(),name
        else:
            shutil.copyfile(source,target)
        for dep in stock.imports(target):
            visit(dep)
        if name in reused:
            assert (BUILD/(name+".olean")).is_file()
        elif not (BUILD/(name+".olean")).is_file():
            stock.kernel(BUILD,name)
        active.remove(name)
        seen.add(name)
        needed.append(name)
    for name in ("ExactWidth23","MixedRowPlan"):
        visit(name)
    assert set(left_names)<=seen and set(width_names)<=seen
    assert {"SurvivorIndex","MixedRowPlan","MixedZddRoute","FourHundredRows","Positive22"}<=seen
    return needed,[("ExactWidth23","FourTermInterval.MaskCapacity.Width23.upper"),
                   ("MixedRowPlan",ns+"row_plan_sound"),("MixedZddRoute",ns+"seed_leaf"),
                   ("SurvivorIndex","Erdos142Interval90.WholeRight.survivorMember_mem")]


if STAGE=="core":
    built,exports=core()
elif STAGE=="join":
    own("core")
    for j in range(127):
        imported=own(f"range{j:03}")
        assert f"MixedChunk{j:03}" in imported
    built=generate(["--join"])
    assert built==["MixedRouteComplete"]
    stock.kernel(BUILD,built[0])
    exports=[(built[0],ns+"all_physical_routed")]
else:
    if not re.fullmatch("range[0-9]{3}",STAGE):
        raise ValueError(STAGE)
    j=int(STAGE[5:])
    assert 0<=j<127
    packet=native_receipt(j)
    inherited=own("core")
    emitted=generate(["--range",str(j),"--block",str(BLOCK),"--page",str(PAGE),"--rows"])
    assert emitted[:3]==["MixedZddRoute","MixedPlan","MixedRowPlan"] and set(emitted[:3])<=inherited
    for name,source in (("MixedZddRoute",ZDD),("MixedPlan",COVER),("MixedRowPlan",COVER)):
        assert (BUILD/(name+".lean")).read_bytes()==(source/(name+".lean")).read_bytes()
    built=emitted[3:]
    root=f"MixedChunk{j:03}"
    ledger=json.loads((BUILD/(root+".json")).read_bytes())
    assert built==ledger["modules"] and built[-1]==root and len(set(built))==len(built)
    assert [ledger["lo"],ledger["hi"]]==packet["ordinal_range"]
    layout=json.loads((COVER/"stock-layout.json").read_bytes())["shards"][j]
    assert [[r["fuel"],r["id"],r["base"],r["lo"],r["hi"]] for r in ledger["subtrees"]]==layout["subtrees"]
    shutil.copyfile(BUILD/(root+".json"),OUT/"subtrees.json")
    for name in built:
        stock.kernel(BUILD,name)
    exports=[(root,ns+f"chunk{j:03}")]

axioms=stock.audit(BUILD,"AuditMixedLeft",exports)
kind={**META,"kind":STAGE}
receipt={**kind,"modules":built,"exports":exports,"commands":commands,"axioms":axioms,"emitter":emitter,
         "dependencies":exchange.provenance,"optional_cache":cache,"base_artifact":provider["id"],
         "base_sha256":provider_digest,"packet":packet,"full_packet_sha256":index["sha256"],
         "full_audit_commit":SUPPORT_SHA}
receipt["objects_sha256"]=exchange.export(OUT/"objects.zip",built,kind)
(OUT/"verified.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf8")
