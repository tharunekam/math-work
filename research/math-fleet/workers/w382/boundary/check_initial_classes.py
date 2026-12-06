"""Compile complete physical 21-point initial classes with their short interval partitions."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from accepted_capacities import restore_capacities
from census22_base import pack,unpack,write_source
from forward_tables import render_tables
from native_project import configure
from ranged_catalogue import check_prefix

mode=sys.argv[1]
build,prior,exe,out=(Path(v).resolve() for v in sys.argv[2:6])
stock,compiler,restore=configure(build,prior,exe)
out.mkdir(parents=True,exist_ok=True)
ns="Erdos142Interval90.Boundary.InitialClasses.Data"
options=["set_option maxHeartbeats 0","set_option maxRecDepth 65536"]
plan=json.loads((HERE/"partition-classes"/"manifest.json").read_bytes())
caps=json.loads((HERE.parent/"census"/"maxima-through-45.json").read_bytes())["caps"]

def kernel(module,imports,lines):
    write_source(build,module,["import "+m for m in imports]+["",*options,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.InitialClasses",""]+lines)
    stock.kernel(build,module)

def nest(items,func):
    if len(items)==1:return items[0]
    mid=len(items)//2
    return func(nest(items[:mid],func),nest(items[mid:],func))

def gather():
    rows=[]
    for depth,count,profiles,_ in plan["depths"]:
        part=[json.loads(l) for l in (HERE/"partition-classes"/f"depth{depth}.jsonl").read_bytes().splitlines()]
        assert len(part)==count and sum(r["profiles"] for r in part)==profiles
        assert all(r["depth"]==depth for r in part)
        rows+=part
    assert sum(r["nodes"] for r in rows)==57278449 and len(rows)==5579
    assert sum(r["profiles"] for r in rows)==10511
    return rows

def prepare():
    assert restore_capacities(build,compiler)["capacities"]==caps
    for directory,names in [("lean",("TruthColumns","TruthSelections")),
                            ("boundary",("BoundarySites","IntervalPartition","InitialClasses"))]:
        for m in names:
            shutil.copyfile(HERE.parent/directory/(m+".lean"),build/(m+".lean"))
    restore("InitialClasses")
    kernel("Class45Data",["InitialClasses","ForwardCap44","ForwardCap45"],
        ["namespace "+ns,*render_tables(45,caps),"end "+ns])
    receipt={"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
             "compiler":compiler,"exit_status":0,"reference_capacities":47599167474}
    f=build/"classes-base.json";f.write_text(json.dumps(receipt)+"\n")
    pack(out/"classes-base.tar.gz",[f,*build.glob("*.lean"),*build.glob("*.olean")])

def restore_base():
    unpack(prior/"classes-base.tar.gz",build)
    r=json.loads((build/"classes-base.json").read_bytes())
    assert r["source"]==os.environ["GITHUB_SHA"] and r["run"]==os.environ["GITHUB_RUN_ID"]
    assert r["compiler"]==compiler and r["exit_status"]==0

def assignments(rows):
    # Largest ranges first gives reproducible, balanced reductions.
    bins=[[] for _ in range(24)]
    loads=[0]*24
    for r in sorted(rows,key=lambda x:(-x["nodes"],x["depth"],x["prefix"])):
        i=min(range(24),key=lambda i:(loads[i],i))
        bins[i].append(r);loads[i]+=r["nodes"]
    return bins

def one_block(label,group):
    text=[];proofs=[];domains=[];native_ground=0
    for row in group:
        d,k,ws=row["depth"],row["prefix"],row["words"]
        name=f"InitialD{d}K{k}"
        namespace=ns+"."+name
        def collect(_module,_imports,space,lines):
            text.extend(["namespace "+space,*lines,"end "+space,""])
        r=check_prefix(45,d,k,21,ws,caps,3000,"Class45Data",namespace,name,collect)
        assert r["nodes"]==row["nodes"] and r["start_banned"]==row["initial_banned"]
        native_ground+=r["ground"]
        text += ["namespace "+namespace,
            f"theorem upper : Domain {d} {k} := by","  intro s free origin density",
            "  have member := covered s (first_free free) origin density",
            f"  have exact_words : words = {ws} := by decide +kernel",
            "  rw [exact_words] at member",
            "  simp only [List.mem_cons,List.not_mem_nil,or_false] at member",
            "  rcases member with "+" | ".join(f"choice{i}" for i in range(len(ws)))]
        for i,part in enumerate(row["parts"]):
            parts=plan["templates"][part]
            text += [f"  · exact partition_case ForwardCap45.all free density choice{i} {parts} "
                     "(by decide) (by decide +kernel)"]
        text += ["end "+namespace,""]
        proofs.append("("+ "one "+namespace+".upper)")
        domains.append(f"[({d},{k})]")
    space=ns+"."+label
    text += ["namespace "+space,
        "def keys : List (Nat × Nat) := "+nest(domains,lambda x,y:f"({x}++{y})"),
        "theorem verified : Certified keys := "+nest(proofs,lambda x,y:f"(combine {x} {y})"),
        "end "+space]
    kernel(label,["Class45Data"],text)
    return native_ground

def aggregate(label,modules):
    lines=["namespace "+ns+"."+label,
        "def keys : List (Nat × Nat) := "+nest([m+".keys" for m in modules],lambda x,y:f"({x}++{y})"),
        "theorem verified : Certified keys := "+nest([m+".verified" for m in modules],lambda x,y:f"(combine {x} {y})"),
        "theorem upper {s : Nat → Bool} (free : Free s 90) (density : count s 0 45 = 21)",
        "    (hit : keys.any (fun p => decide (mask s 0 p.1 = p.2)) = true) : count s 0 90 ≤ 40 :=",
        "  apply_checked verified free density hit","end "+ns+"."+label]
    kernel(label,modules,lines)

def part():
    restore_base()
    all_rows=gather()
    if mode=="pilot":
        group=[min((r for r in all_rows if r["depth"]==d),key=lambda r:(r["nodes"],r["prefix"]))
               for d in (10,12,14,16,18,20)]
        stem="InitialPilot"
    else:
        number=int(sys.argv[6]);group=assignments(all_rows)[number]
        stem=f"InitialPart{number:02}"
    # Up to 24 original classes share one kernel invocation. The search
    # for each individual class is still subdivided into 3,000-node proofs.
    batches=[group[k:k+24] for k in range(0,len(group),24)]
    modules=[stem+f"Block{i:02}" for i in range(len(batches))]
    with ThreadPoolExecutor(max_workers=2) as pool:
        results=list(pool.map(one_block,modules,batches))
    aggregate(stem,modules)
    audit=stock.audit(build,stem+"Audit",[(stem,ns+"."+stem+".upper")])
    rec={"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
        "classes":[[r["depth"],r["prefix"]] for r in group],"profiles":sum(r["profiles"] for r in group),
        "nodes":sum(r["nodes"] for r in group),"ground":sum(results),"axioms":audit,"exit_status":0}
    receipt=build/(stem+".json");receipt.write_text(json.dumps(rec,indent=2)+"\n")
    files=[build/(m+suffix) for m in [*modules,stem] for suffix in (".lean",".olean",".command",".log")]
    pack(out/(stem+".tar.gz"),[receipt,*files])
    print(json.dumps({k:v for k,v in rec.items() if k!="classes"}),flush=True)

def join():
    restore_base();expected=assignments(gather());parts=[]
    for i,group in enumerate(expected):
        name=f"InitialPart{i:02}";unpack(Path(sys.argv[6])/(name+".tar.gz"),build)
        rec=json.loads((build/(name+".json")).read_bytes())
        assert rec["source"]==os.environ["GITHUB_SHA"] and rec["run"]==os.environ["GITHUB_RUN_ID"]
        assert rec["compiler"]==compiler and rec["exit_status"]==0
        assert rec["classes"]==[[r["depth"],r["prefix"]] for r in group]
        parts.append(name)
    name="InitialClassesComplete";aggregate(name,parts)
    audit=stock.audit(build,"AuditInitialClassesComplete",[(name,ns+"."+name+".upper")])
    report={"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
        "original_profiles":10511,"classes":5579,"numerical_nodes":57278449,"axioms":audit,"exit_status":0}
    (out/"initial-classes-complete.json").write_text(json.dumps(report,indent=2)+"\n")
    pack(out/"initial-classes-complete.tar.gz",[p for p in build.iterdir() if
         p.suffix in (".lean",".olean",".log",".command",".json")])
    print(json.dumps(report),flush=True)

if mode=="prepare":prepare()
elif mode in ("pilot","part"):part()
elif mode=="join":join()
else:raise ValueError(mode)
