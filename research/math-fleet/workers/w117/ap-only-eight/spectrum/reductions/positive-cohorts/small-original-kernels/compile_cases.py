"""Compile exact signed historical exclusions from small positive-RUP source proofs."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, zipfile

def sha(data):
    return hashlib.sha256(data).hexdigest()

def physical_source():
    db = []
    origins = []
    for m, sign, kind in ((2, -1, "red"), (16, 1, "blue")):
        for d in range(1, 277 // m + 1):
            for a in range(278 - m*d):
                db.append([sign*(1+a+t*d) for t in range(m+1)])
                origins.append(f".{kind} {a} {d}")
    for d in range(1, 140):
        db.append([-(279-2*d), -(279-d)])
        origins.append(f".pair {d}")
    db.extend([[-278], [-277], list(range(262, 277))])
    origins.extend([".last", ".previous", ".witness"])
    raw="p cnf 278 21602\n"+"".join(" ".join(map(str,c))+" 0\n" for c in db)
    assert len(db)==21602 and sha(raw.encode())=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
    return db, origins

def replay(db,row,hints):
    a={-x for x in row}
    for j,h in enumerate(hints):
        assert 1<=h<=len(db)
        c=db[h-1]
        assert not any(x in a for x in c)
        remain=[x for x in c if -x not in a]
        if len(remain)==1:
            a.add(remain[0])
        else:
            assert not remain and j+1==len(hints)
            return
    raise ValueError("missing conflict")

def literals(row):
    return "["+",".join(f"({abs(x)-1},{str(x>0).lower()})" for x in row)+"]"

def source(case,original,origins):
    base=len(original); db=original.copy()
    for row,hints in case["steps"]:
        replay(db,row,hints)
        db.append(row)
    g=case["guard"]
    assert case["steps"][-1][0]==[-x for x in g]
    used=sorted({h for _,hs in case["steps"] for h in hs if h<=base})
    indices={h:i for i,h in enumerate(used,1)}
    def remap(h):
        return indices[h] if h<=base else len(used)+h-base
    def refs(hs):
        return "["+",".join(str(remap(h)) for h in hs)+"]"
    before=",\n".join("  ("+literals(row)+","+refs(hs)+")" for row,hs in case["steps"][:-1])
    named=f"HistoricalCase{case['id']}"
    last=refs(case["steps"][-1][1])
    text = ("import HistoricalRUPBase\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
            +f"namespace {named}\nopen Green17Bridge Green17Bridge.RUP W117HistoricalRUP\n"
            +"def guard : Clause := "+literals(g)+"\n"
            +"private def origins : List Origin := [\n  "+",\n  ".join(origins[h-1] for h in used)+"\n]\n"
            +"private def steps : List Step := [\n"+before+"\n] ++ [(negGuard guard,"+last+")]\n"
            +"private theorem valid : origins.all Origin.valid = true := by decide +kernel\n"
            +"private theorem checked : checkAdditions (origins.map Origin.clause).toArray steps = true := by decide +kernel\n"
            +"theorem original (f : Nat → Bool) (hf : counterexampleCNF.eval f = true) : Blocked f guard := by\n"
            +"  apply blocked_of_negGuard\n"
            +"  apply consequence f hf origins valid steps checked (negGuard guard,"+last+")\n"
            +"  apply List.mem_append_right\n  exact List.mem_cons_self\n"
            +"end "+named+"\n#print axioms "+named+".original\n")
    return named,text

def main():
    repo,folder,out,shard=Path(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),int(sys.argv[4])
    out=out.resolve();out.mkdir(parents=True,exist_ok=True)
    base=repo/"research/math-fleet/workers/w117/ap-only-eight"
    archive=repo/"research/math-fleet/workers/w117/chunk-verification/verified/linked-eight/original/eight.zip"
    assert sha(archive.read_bytes())=="c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"
    with zipfile.ZipFile(archive) as z:
        (out/"KernelBridge.olean").write_bytes(z.read("formal/KernelBridge.olean"))
    cases=json.loads((folder/"checked-cases.json").read_text())
    roster_bytes=(folder/"canonical-roster.json").read_bytes()
    assert sha(roster_bytes)==cases["roster_sha256"]
    roster=json.loads(roster_bytes)
    assert len(roster)==2191 and len(cases["cases"])==126
    db,origins=physical_source()
    buckets=[[] for _ in range(4)]
    weights=[0]*4
    for case in sorted(cases["cases"],key=lambda c:(-len(c["steps"]),c["id"])):
        if len(case["steps"])==2:
            i=0
        else:
            i=min(range(1,4),key=lambda k:weights[k])
        weights[i]+=sum(len(h) for _,h in case["steps"])
        buckets[i].append(case)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(out),os.environ.get("LEAN_PATH","")]))
    def compile_it(name,needle):
        p=out/(name+".lean")
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",p.read_text())
        subprocess.run([sys.executable,str(base/"compile_module.py"),name],cwd=out,env=env,check=True)
        receipt=json.loads((out/(name+".json")).read_text())
        assert receipt["exit"]==0 and needle in receipt["stdout"] and "4.33.1" in receipt["lean"]
        assert receipt["source_sha256"]==sha(p.read_bytes()) and receipt["object_sha256"]==sha((out/(name+".olean")).read_bytes())
        ax=re.findall(r"depends on axioms: \[([^\]]*)\]",receipt["stdout"])
        assert ax and all({x.strip() for x in a.split(",")}<={"propext","Quot.sound","Classical.choice"} for a in ax)
        return receipt
    shutil.copyfile(folder/"HistoricalRUPBase.lean",out/"HistoricalRUPBase.lean")
    common=compile_it("HistoricalRUPBase","W117HistoricalRUP.consequence")
    results=[]
    for case in sorted(buckets[shard],key=lambda c:(len(c["steps"]),c["id"])):
        assert case["guard"]==roster[case["id"]]
        module,src=source(case,db,origins)
        (out/(module+".lean")).write_text(src)
        rec=compile_it(module,module+".original")
        results.append(dict(id=case["id"],signed_guard=case["guard"],module=module+".original",
                            steps=len(case["steps"]),hints=sum(len(h) for _,h in case["steps"]),kernel_receipt=rec))
        log=dict(whole_H4_proved=False,ordinary_kernel=True,source_sha256=cases["original_sha256"],
                 roster_sha256=cases["roster_sha256"],shard=shard,expected_ids=sorted(c["id"] for c in buckets[shard]),
                 source_head=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],cases=results)
        (out/f"actual-{shard}.json").write_text(json.dumps(log,indent=2)+"\n")
        print("GENUINE_ORIGINAL_SIGNED",case["id"],rec["source_sha256"],rec["object_sha256"],flush=True)
if __name__=="__main__":
    main()
