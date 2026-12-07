"""Recover a closed range of the original physical 21-point classifier in bounded pieces."""
from argparse import ArgumentParser
from collections import defaultdict
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent
sys.path.insert(0,str(CENSUS))
sys.path.insert(0,str(CENSUS.parent/"boundary"))
from dense_prefix_forest import prefix_forest, lean_forest
from fibre_archives import pack, restore
from masked_partition_project import fold
from native_project import configure

p = ArgumentParser(description=__doc__)
p.add_argument("stage",choices=["ground","join"])
p.add_argument("build",type=Path)
p.add_argument("prior",type=Path)
p.add_argument("compiler",type=Path)
p.add_argument("base",type=Path)
p.add_argument("output",type=Path)
p.add_argument("--shard",type=int)
p.add_argument("--parts",type=Path)
args = p.parse_args()
plan = json.loads((HERE/"plan.json").read_bytes())
space = "Erdos142Interval90.Fibre21.Checked"
base = "Fibre21Scores"
build, out = args.build.resolve(), args.output.resolve()
build.mkdir(parents=True,exist_ok=True)
out.mkdir(parents=True,exist_ok=True)
assert not any(build.iterdir()), "Use an empty directory"
stock, version, _ = configure(build,args.prior.resolve(),args.compiler.resolve())
archive = args.base.resolve()
assert archive.stat().st_size == plan["base"]["bytes"]
assert sha256(archive.read_bytes()).hexdigest() == plan["base"]["sha256"]
with ZipFile(archive) as source:
    assert source.testzip() is None and len(source.namelist())==len(set(source.namelist()))
    packed = out/"original-base.zip"
    packed.write_bytes(source.read("fibre21-base.zip"))
original = restore(packed,build,dict(worker=plan["original_worker"],run=str(plan["original_run"]),
                   compiler=version,kind="base",exit_status=0))
packed.unlink()
caps = json.loads((build/"caps.json").read_bytes())
small = (build/"small.bin").read_bytes()
assert len(small)==2**20
table = (CENSUS/"population21-front12.tsv").read_bytes()
assert sha256(table).hexdigest()=="7c3c79f3f795d2ff8f3588dce4b65a41c014591d2365265442020d07de46aba3"
origin = [tuple(map(int,l.split())) for l in table.splitlines()]
plan_hash = sha256((HERE/"plan.json").read_bytes()).hexdigest()
identity = dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],
                compiler=version,plan_sha256=plan_hash,original_run=plan["original_run"])
started = time.monotonic()
deadline = started+5*3600
processes = []
owned = set()

def process(working, log, *arguments):
    # Keep a full hour outside the proof budget for diagnostics and artifact preservation.
    remaining = deadline-time.monotonic()
    if remaining<5:
        raise TimeoutError("Proof budget reached")
    command = [str(args.compiler.resolve()),"-DwarningAsError=true",*arguments]
    log.with_suffix(".command").write_text(json.dumps(command)+"\n",encoding="utf-8")
    before = time.monotonic()
    with log.open("wb") as stream:
        try:
            rc = subprocess.run(command,cwd=working,env=os.environ|{"LEAN_PATH":str(working)},
                                stdout=stream,stderr=subprocess.STDOUT,timeout=min(1800,remaining)).returncode
        except subprocess.TimeoutExpired:
            rc = None
    result = dict(source_sha256=sha256((working/arguments[-1]).read_bytes()).hexdigest(),
                  module=Path(arguments[-1]).stem,command=command,exit_status=rc,
                  seconds=time.monotonic()-before,stdout_sha256=sha256(log.read_bytes()).hexdigest())
    target = working/arguments[arguments.index("-o")+1] if "-o" in arguments else None
    if target is not None and target.is_file():
        result.update(object_sha256=sha256(target.read_bytes()).hexdigest(),object_bytes=target.stat().st_size)
    result["accepted"] = rc==0 and (target is None or result.get("object_bytes",0)>64)
    processes.append(result)
    print("W382_FIBRE43_PROCESS "+json.dumps(result),flush=True)
    if not result["accepted"]:
        raise RuntimeError(log.read_text(encoding="utf-8",errors="replace")[-5000:] or str(result))

stock.checked_process = process

def emit(name,dependencies,statements):
    imports = ["import "+d for d in dict.fromkeys(dependencies)]
    text = imports+["","namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.Fibre21","set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(text+statements+["","end "+space,""]),
                                     encoding="utf-8",newline="\n")
    owned.add(name)
    stock.kernel(build,name)

def words_for(keys):
    selected = set(keys)
    bins = defaultdict(list)
    manifest = json.loads((CENSUS/"population21/manifest.json").read_bytes())
    count = 0
    for chunk in manifest["chunks"]:
        raw=(CENSUS/"population21"/chunk["name"]).read_bytes()
        assert len(raw)==chunk["bytes"] and sha256(raw).hexdigest()==chunk["sha256"]
        assert count==chunk["first"]
        word, gap, shift = chunk["prior"],0,0
        for byte in raw:
            gap |= (byte&127)<<shift
            if byte&128:
                shift+=7
                continue
            assert gap>0
            word+=gap
            if word%4096 in selected:
                bins[word%4096].append(word)
            gap=shift=0
            count+=1
        assert not shift and not gap and word==chunk["last"] and count==chunk["stop"]
    assert count==8281508
    return bins

def forest(entry,words):
    key=entry["key"]
    assert origin[key][1:3]==(len(words),entry["visits"]) and len(words)==entry["words"]
    state,tree,visits=prefix_forest(21,key,words,small,caps,budget=plan["budget"],
                                    terminal_cost=plan["terminal_cost"])
    assert visits==entry["visits"]
    lines=[]
    root=lean_forest(state,tree,"(continuation backScore Back.rows)",f"{key:04}",lines)
    lines=[line.removeprefix("private ") for line in lines]
    ground=sum(line.endswith(" := by decide +kernel") for line in lines)
    assert ground==entry["ground"] and len(lines)-ground==entry["joins"]
    return state,lines,root

per_module=12
label=re.compile(r"\btree\d{4}x\d+\b")
def module_for(index):
    return f"Fibre21L43Ground{index//per_module:04}"

def ground(shard):
    spec=plan["shards"][shard]
    lo,hi=spec["first"],spec["stop"]
    assert spec["index"]==shard and lo%per_module==hi%per_module==0
    relevant=[e for e in plan["keys"] if e["ground_start"]<hi and lo<e["ground_stop"] and e["ground"]]
    bins=words_for(e["key"] for e in relevant)
    by_module=defaultdict(list)
    for e in relevant:
        _,lines,_=forest(e,bins[e["key"]])
        leaves=[line for line in lines if line.endswith(" := by decide +kernel")]
        for i,line in enumerate(leaves,e["ground_start"]):
            if lo<=i<hi: by_module[module_for(i)].append(line)
    assert sum(map(len,by_module.values()))==hi-lo
    for name,lines in by_module.items():
        assert len(lines)==per_module
        emit(name,[base],lines)
    return dict(shard=shard,first=lo,stop=hi,modules=list(by_module),ground=hi-lo)

def join(directory):
    for spec in plan["shards"]:
        i=spec["index"]
        restore(directory/f"ground-{i:02}.zip",build,dict(identity,stage="ground",complete=True,
                shard=i,first=spec["first"],stop=spec["stop"],ground=spec["stop"]-spec["first"]))
    bins=words_for(e["key"] for e in plan["keys"] if e["ground"])
    cases,roots=[],[]
    for e in plan["keys"]:
        key=e["key"]
        tag=f"{key:04}"
        decl=f"theorem case{tag} : Segment {key} {key+1} := "
        if not e["ground"]:
            d,a=divmod(e["obstruction"],12)
            cases.append(decl+f"obstructed (a := {a}) (d := {d}) (by decide) (by decide) (by decide +kernel)")
            continue
        state,lines,root=forest(e,bins[key])
        ground_index=e["ground_start"]
        providers={}
        joins=[]
        for line in lines:
            name=label.findall(line)[0]
            if line.endswith(" := by decide +kernel"):
                providers[name]=module_for(ground_index)
                ground_index+=1
            else:
                joins.append(line)
        assert ground_index==e["ground_stop"]
        for off in range(0,len(joins),96):
            name=f"Fibre21L43Join{tag}x{off//96:03}"
            batch=joins[off:off+96]
            deps=[base]
            for line in batch:
                head,*children=label.findall(line)
                for child in children:
                    dep=providers[child]
                    if dep!=name: deps.append(dep)
                providers[head]=name
            emit(name,deps,batch)
        roots.append(providers[root])
        cases.append(decl+f"singleton (need := {state[3]}) (ban := {state[2]}) short_valid back_valid "
                     f"Front.rows Back.rows (by decide) (by decide +kernel) (by decide +kernel) {root}")
    combined=fold([f"case{k:04}" for k in range(plan["start"],plan["stop"])],lambda a,b:f"(combine {a} {b})")
    name="Fibre21Lane43"
    decl="checked1675to1704"
    emit(name,[base,*roots],cases+[f"theorem {decl} : Segment 1675 1704 := "+combined])
    audit="Audit"+name
    owned.add(audit)
    axioms=stock.audit(build,audit,[(name,space+"."+decl)])
    return dict(declaration=space+"."+decl,axioms=axioms,**plan["totals"])

receipt=dict(identity,stage=args.stage,complete=False,shard=args.shard)
try:
    result=ground(args.shard) if args.stage=="ground" else join(args.parts.resolve())
    receipt.update(result,complete=True)
finally:
    receipt.update(processes=processes,seconds=time.monotonic()-started)
    suffix=f"ground-{args.shard:02}" if args.stage=="ground" else "lane43-join"
    outputs=[p for p in build.iterdir() if p.stem in owned and
             p.suffix in {".lean",".olean",".command",".log",".jsonl"}]
    checksum=pack(out/(suffix+".zip"),outputs,receipt)
    (out/(suffix+".json")).write_text(json.dumps(dict(receipt,archive_sha256=checksum),indent=2)+"\n",
                                       encoding="utf-8")
    print("W382_FIBRE43_RECEIPT "+json.dumps({k:v for k,v in receipt.items() if k!="processes"}),flush=True)
