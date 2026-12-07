"""Compile and join all 21-point front classes against their true 90-site continuations."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"boundary"))
from masked_partition_project import prepare, fold
from native_project import configure
from dense_prefix_forest import prefix_forest, lean_forest
from dense_scores import emit_scores
from fibre_archives import pack, restore

mode=sys.argv[1]
build,prior,lean,archives,output=(Path(x).resolve() for x in sys.argv[2:7])
build.mkdir(parents=True,exist_ok=True)
output.mkdir(parents=True,exist_ok=True)
space="Erdos142Interval90.Fibre21.Checked"
base="Fibre21Scores"
plan=json.loads((HERE/"fibre21-lanes.json").read_bytes())
table=(HERE/"population21-front12.tsv").read_bytes()
assert sha256(table).hexdigest()=="7c3c79f3f795d2ff8f3588dce4b65a41c014591d2365265442020d07de46aba3"
front=[tuple(map(int,l.split())) for l in table.splitlines()]
assert [r[0] for r in front]==list(range(4096))
plan_rows=plan["lanes"]
assert len(plan_rows)==96 and plan_rows[0]["first"]==0 and plan_rows[-1]["stop"]==4096
assert all(left["stop"]==right["first"] for left,right in zip(plan_rows,plan_rows[1:]))
source=os.environ["GITHUB_SHA"]
run=os.environ["GITHUB_RUN_ID"]
if mode=="prepare":
    stock,version,caps,small,_=prepare(build,prior,lean,"Fibre21",space)
    (build/"small.bin").write_bytes(small)
    (build/"caps.json").write_text(json.dumps(caps))
else:
    stock,version,_=configure(build,prior,lean)
identity=dict(worker=source,run=run,compiler=version)

def emit(name,deps,body):
    rows=["import "+p for p in dict.fromkeys(deps)]+["","namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.DensePopulation",
        "open Erdos142Interval90.Fibre21","set_option maxRecDepth 131072","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(rows+body+["end "+space,""]),
                                     encoding="utf-8",newline="\n")
    stock.kernel(build,name)

def words_for(lo,hi):
    data=defaultdict(list)
    doc=json.loads((HERE/"population21/manifest.json").read_bytes())
    count=0
    for part in doc["chunks"]:
        raw=(HERE/"population21"/part["name"]).read_bytes()
        assert sha256(raw).hexdigest()==part["sha256"] and len(raw)==part["bytes"]
        word=part["prior"]
        assert count==part["first"]
        gap=0; unit=1
        for byte in raw:
            gap+=(byte&127)*unit
            if byte>=128:
                unit*=128
                continue
            assert gap>0
            word+=gap
            key=word%4096
            if lo<=key<hi:
                data[key].append(word)
            gap=0; unit=1; count+=1
        assert gap==0 and unit==1 and word==part["last"] and count==part["stop"]
    assert count==8281508
    return data

def case(key,words):
    _,qty,expected,_,obstruction=front[key]
    assert qty==len(words)
    tag=f"{key:04}"
    name="Fibre21Key"+tag
    statement=f"theorem case{tag} : Segment {key} {key+1} :="
    if obstruction>=0:
        assert not words and not expected
        d,a=divmod(obstruction,12)
        return [],statement+f" obstructed (a := {a}) (d := {d}) (by decide) (by decide) (by decide +kernel)",0
    state,tree,visits=prefix_forest(21,key,words,small,caps,budget=2400,terminal_cost=71)
    assert visits==expected
    rows=[]
    predicate="(continuation backScore Back.rows)"
    root=lean_forest(state,tree,predicate,tag,rows)
    # Import only the earlier pages whose theorems this page actually calls.
    # This preserves the binary search tree and bounds the number of declarations per file.
    chunk=56
    groups=[]
    label=re.compile(r"\btree"+tag+r"x(\d+)\b")
    for first in range(0,len(rows),chunk):
        index=first//chunk
        imports=set()
        content=[]
        for i,line in enumerate(rows[first:first+chunk],start=first):
            references=[int(m) for m in label.findall(line)]
            assert references[0]==i and all(j<i for j in references[1:])
            imports.update(j//chunk for j in references[1:] if j//chunk!=index)
            content.append(line.removeprefix("private "))
        m=f"{name}Page{index:04}"
        emit(m,[base,*[groups[k] for k in sorted(imports)]],content)
        groups.append(m)
    theorem=statement+f" singleton (need := {state[3]}) (ban := {state[2]}) short_valid back_valid Front.rows Back.rows (by decide) (by decide +kernel) (by decide +kernel) {root}"
    return [groups[-1]],theorem,visits

def prove_keys(name,lo,hi):
    bins=words_for(lo,hi)
    with ThreadPoolExecutor(max_workers=2) as pool:
        cases=list(pool.map(lambda k:case(k,bins.get(k,[])),range(lo,hi)))
    deps=[m for group,_,_ in cases for m in group]
    lines=[s for _,s,_ in cases]
    proof=fold([f"case{k:04}" for k in range(lo,hi)],lambda a,b:f"(combine {a} {b})")
    number=sum(len(ws) for ws in bins.values())
    nodes=sum(v for _,_,v in cases)
    decl=f"checked{lo:04}to{hi:04}"
    emit(name,[base,*deps],lines+[f"theorem {decl} : Segment {lo} {hi} := "+proof])
    audit=stock.audit(build,"Audit"+name,[(name,space+"."+decl)])
    return dict(first=lo,stop=hi,words=number,front_nodes=nodes,declaration=decl,axioms=audit)

def owned(prefixes):
    return [p for p in build.iterdir() if p.name.startswith(prefixes) and
            p.suffix in (".lean",".olean",".command",".log",".jsonl")]

if mode=="prepare":
    emit_scores(base,caps,emit,"Fibre21")
    sample="Fibre21Calibration"
    pilot=prove_keys(sample,131,132)
    assert pilot["words"]==6 and pilot["front_nodes"]==14743
    audit=stock.audit(build,"AuditFibre21Base",[(base,space+".short_valid"),(base,space+".back_valid")]+
        [("Fibre21","Erdos142Interval90.Fibre21."+n) for n in ("continuation_sound","combine","singleton","upper")])
    metadata=dict(identity,kind="base",pilot=pilot,axioms=audit,exit_status=0)
    inputs=[p for p in build.iterdir() if p.suffix in (".lean",".olean",".command",".log",".jsonl") or p.name in ("small.bin","caps.json")]
    checksum=pack(output/"fibre21-base.zip",inputs,metadata)
elif mode=="part":
    index=int(sys.argv[7])
    spec=plan_rows[index]
    assert spec["index"]==index
    original=restore(archives/"fibre21-base.zip",build,dict(identity,kind="base",exit_status=0))
    caps=json.loads((build/"caps.json").read_bytes())
    small=(build/"small.bin").read_bytes()
    assert len(small)==2**20
    before={p.name for p in build.iterdir()}
    name=f"Fibre21Lane{index:02}"
    checked=prove_keys(name,spec["first"],spec["stop"])
    assert checked["words"]==spec["expected_words"] and checked["front_nodes"]==spec["front_nodes"]
    metadata=dict(identity,kind="part",index=index,root=name,exit_status=0,**checked)
    # Calibration key 131 can occur in this lane. Its original objects in the base
    # have exactly the same sources and belong to the common archive.
    added=[p for p in build.iterdir() if p.name not in before and p.suffix in (".lean",".olean",".command",".log",".jsonl")]
    checksum=pack(output/f"fibre21-part-{index:02}.zip",added,metadata)
elif mode=="join":
    restore(archives/"fibre21-base.zip",build,dict(identity,kind="base",exit_status=0))
    checked=[]
    for spec in plan_rows:
        i=spec["index"]
        path=archives/f"fibre21-part-{i:02}.zip"
        rec=restore(path,build,dict(identity,kind="part",index=i,first=spec["first"],stop=spec["stop"],exit_status=0))
        assert rec["front_nodes"]==spec["front_nodes"] and rec["words"]==spec["expected_words"]
        checked.append(rec)
    assert sum(r["words"] for r in checked)==8281508
    root="Fibre21Universal"
    combined=fold([r["declaration"] for r in checked],lambda a,b:f"(combine {a} {b})")
    emit(root,[r["root"] for r in checked],["theorem all_segments : Segment 0 4096 := "+combined,
        "theorem upper21 {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21) :",
        "    count s 0 90 ≤ 40 := Fibre21.upper all_segments free size"])
    audit=stock.audit(build,"Audit"+root,[(root,space+"."+n) for n in ("all_segments","upper21")])
    metadata=dict(identity,kind="joined",root=root,parts=len(checked),words=8281508,axioms=audit,exit_status=0)
    checksum=pack(output/"fibre21-universal.zip",owned((root,"Audit"+root)),metadata)
elif mode in ("recovery-slice", "recovery-join"):
    recovery = json.loads((HERE / "fibre21-lane43-recovery.json").read_bytes())
    lane = recovery["lane"]
    groups = recovery["groups"]
    assert lane == plan_rows[43]
    assert groups[0]["first"] == lane["first"] and groups[-1]["stop"] == lane["stop"]
    assert all(left["stop"] == right["first"] for left, right in zip(groups, groups[1:]))
    assert all(group["index"] == i and group["first"] < group["stop"] for i, group in enumerate(groups))
    assert sum(group["words"] for group in groups) == lane["expected_words"]
    assert sum(group["nodes"] for group in groups) == lane["front_nodes"]
    parent_run = str(recovery["parent_run"])
    original_id = dict(worker=recovery["source"], run=parent_run, compiler=version)
    restore(archives / "fibre21-base.zip", build, dict(original_id, kind="base", exit_status=0))
    caps = json.loads((build / "caps.json").read_bytes())
    small = (build / "small.bin").read_bytes()
    assert len(small) == 2**20
    before = {p.name for p in build.iterdir()}
    ancestry = dict(parent_run=parent_run, parent_job=recovery["parent_job"], base_artifact=recovery["base_artifact_id"])
    if mode == "recovery-slice":
        index = int(sys.argv[7])
        assert 0 <= index < len(groups)
        group = groups[index]
        name = f"Fibre21Recovery43Slice{index:02}"
        checked = prove_keys(name, group["first"], group["stop"])
        assert (checked["words"], checked["front_nodes"]) == (group["words"], group["nodes"])
        metadata = dict(identity, **ancestry, kind="recovered-slice", index=index, root=name, exit_status=0, **checked)
        archive_name = f"fibre21-recovery43-slice-{index:02}.zip"
    else:
        slices = []
        for group in groups:
            index = group["index"]
            expected = dict(identity, **ancestry, kind="recovered-slice", index=index,
                            first=group["first"], stop=group["stop"], words=group["words"],
                            front_nodes=group["nodes"], exit_status=0)
            saved = restore(archives / f"fibre21-recovery43-slice-{index:02}.zip", build, expected)
            slices.append(saved)
        name = "Fibre21RecoveredLane43"
        proof = fold([item["declaration"] for item in slices], lambda a,b: f"(combine {a} {b})")
        decl = f"checked{lane['first']:04}to{lane['stop']:04}"
        emit(name, [item["root"] for item in slices], [
            f"theorem {decl} : Segment {lane['first']} {lane['stop']} := " + proof])
        audit = stock.audit(build, "Audit" + name, [(name, space + "." + decl)])
        metadata = dict(identity, **ancestry, kind="recovered-part", index=43, root=name,
                        first=lane["first"], stop=lane["stop"], words=lane["expected_words"],
                        front_nodes=lane["front_nodes"], declaration=decl, axioms=audit, exit_status=0)
        archive_name = "fibre21-recovered-lane-43.zip"
    added = [p for p in build.iterdir() if p.name not in before
             and p.suffix in (".lean", ".olean", ".command", ".log", ".jsonl")]
    checksum = pack(output / archive_name, added, metadata)
elif mode in ("guarded-interval", "guarded-lane"):
    wave = json.loads((HERE/"fibre21-failed-lanes.json").read_bytes())
    lane_number = int(sys.argv[7])
    entry, = [e for e in wave["lanes"] if e["index"] == lane_number]
    spec = entry["parent"]
    assert spec == plan_rows[lane_number] and lane_number in (1, 15, 28, 31)
    groups = entry["groups"]
    assert groups[0]["first"] == spec["first"] and groups[-1]["stop"] == spec["stop"]
    assert all(left["stop"] == right["first"] for left, right in zip(groups, groups[1:]))
    assert sorted(i for worker in entry["workers"] for i in worker) == list(range(len(groups)))
    for i, g in enumerate(groups):
        assert g["index"] == i and g["first"] < g["stop"]
        rows = front[g["first"]:g["stop"]]
        assert sum(r[1] for r in rows) == g["words"] and sum(r[2] for r in rows) == g["nodes"]
    assert sum(g["words"] for g in groups) == spec["expected_words"]
    assert sum(g["nodes"] for g in groups) == spec["front_nodes"]
    parent = dict(worker=wave["source"],run=str(wave["original_run"]),compiler=version)
    restore(archives/"fibre21-base.zip",build,dict(parent,kind="base",exit_status=0))
    before = {p.name for p in build.iterdir()}
    origin = dict(original_worker=wave["source"],original_run=wave["original_run"],
                  original_job=entry["job"],base_artifact=wave["base_artifact"],
                  base_digest=wave["base_digest"],original_lane=lane_number)
    if mode == "guarded-interval":
        index = int(sys.argv[8])
        assert 0 <= index < len(groups)
        g = groups[index]
        caps = json.loads((build/"caps.json").read_bytes())
        small = (build/"small.bin").read_bytes()
        assert len(small) == 2**20
        name = f"Fibre21ResumeL{lane_number:02}I{index:02}"
        checked = prove_keys(name,g["first"],g["stop"])
        assert checked["words"] == g["words"] and checked["front_nodes"] == g["nodes"]
        metadata = dict(identity,**origin,kind="verified-interval",index=index,root=name,exit_status=0,**checked)
        filename = f"fibre21-L{lane_number:02}-I{index:02}.zip"
    else:
        restored = []
        for g in groups:
            i = g["index"]
            path = archives/f"fibre21-L{lane_number:02}-I{i:02}.zip"
            expected = dict(identity,**origin,kind="verified-interval",index=i,
                         first=g["first"],stop=g["stop"],words=g["words"],front_nodes=g["nodes"],
                         root=f"Fibre21ResumeL{lane_number:02}I{i:02}",
                         declaration=f"checked{g['first']:04}to{g['stop']:04}",exit_status=0)
            restored.append(restore(path,build,expected))
        name = f"Fibre21ResumeLane{lane_number:02}"
        decl = f"checked{spec['first']:04}to{spec['stop']:04}"
        proof = fold([r["declaration"] for r in restored],lambda a,b:f"(combine {a} {b})")
        emit(name,[r["root"] for r in restored],[f"theorem {decl} : Segment {spec['first']} {spec['stop']} := "+proof])
        audit = stock.audit(build,"Audit"+name,[(name,space+"."+decl)])
        metadata = dict(identity,**origin,kind="verified-lane",index=lane_number,root=name,
                    first=spec["first"],stop=spec["stop"],words=spec["expected_words"],
                    front_nodes=spec["front_nodes"],declaration=decl,axioms=audit,exit_status=0)
        filename = f"fibre21-recovered-lane-{lane_number:02}.zip"
    added = [p for p in build.iterdir() if p.name not in before
             and p.suffix in (".lean",".olean",".command",".log",".jsonl")]
    checksum = pack(output/filename,added,metadata)
else:
    raise ValueError(mode)
record=dict(metadata,command=sys.argv,archive_sha256=checksum)
tag = (f"-{lane_number:02}-{index:02}" if mode=="guarded-interval" else f"-{lane_number:02}" if mode=="guarded-lane" else "-"+str(index) if mode in ("part","recovery-slice") else "")
(output/("receipt-"+mode+tag+".json")).write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
