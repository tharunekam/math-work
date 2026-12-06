"""Reproduce six independently replayed initial cases, without solving SAT."""
import gzip, hashlib, json, pathlib, re, sys, os, subprocess
root=pathlib.Path(__file__).resolve().parents[2]
dest=pathlib.Path(__file__).resolve().parent
m=json.loads((root/"verification/archive-next-kernels/replay-manifest.json").read_text())
def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
def read(p):
    return (root/p).read_bytes()
raw=read("inputs/formula.cnf")
assert blob(raw)==m["cnf_blob"]
orig=[list(map(int,s.split()))[:-1] for s in raw.decode().strip().splitlines()[1:]]
assert len(orig)==21602
geo=[]
for name,length,pol in [("red",2,-1),("blue",16,1)]:
    for d in range(1,277//length+1):
        for a in range(278-length*d):
            geo.append((f".{name} {d-1} {a}",[pol*(a+t*d+1) for t in range(length+1)]))
for d in range(1,140):
    geo.append((f".pair {d-1}",[-(279-2*d),-(279-d)]))
geo += [(".end277",[-278]),(".end276",[-277]),(".witness",list(range(262,277)))]
assert [c for _,c in geo]==orig
raw=read("frontier/historical-cover/HistoricalCover.lean")
assert blob(raw)==m["tree_blob"]
trees={}
for name,line in re.findall(r"(?:private )?def (part[0-9]+|historicalTree) : CaseTree :=\s*\n\s*([^\n]+)",raw.decode()):
    toks=re.findall(r"\(|\)|\.split|\.leaf|part\d+|\d+",line)
    assert "".join(toks)==re.sub(r"\s","",line)
    it=iter(toks)
    def parse():
        t=next(it)
        if t==".leaf": return None
        if t in trees: return trees[t]
        assert t=="(" and next(it)==".split"
        v=int(next(it))+1
        y,n=parse(),parse()
        assert next(it)==")"
        return (v,y,n)
    trees[name]=parse()
    assert next(it,None) is None
guards=[]
def walk(t,g):
    if t is None:
        guards.append(g)
    else:
        walk(t[1],g+[t[0]])
        walk(t[2],g+[-t[0]])
walk(trees["historicalTree"],[])
idx={tuple(sorted(g)):i for i,g in enumerate(guards)}
assert len(guards)==len(idx)==2191
def read_json(p):
    return json.loads(read(p))
prior=set(read_json("verification/composition/parent-union-v3.json")["covered_ids"])
prior.update(read_json("verification/deeper-five-guard-lift.json")["source_bound_new_exact_guards"])
prior.update(read_json("verification/deeper-kernels/manifest.json")["additional_ids"])
prior.update(read_json("verification/deeper-archive-kernels/replay-manifest.json")["new_ids"])
prior.update(m["new_ids"])
assert len(prior)==m["candidate_union"]==672
def replay(db,steps):
    db=list(db)
    for clause,hints in steps:
        a={-x for x in clause}
        assert len(a)==len(clause) and not any(x in a for x in clause)
        done=False
        for j,h in enumerate(hints):
            assert 1<=h<=len(db)
            d=db[h-1]
            assert not any(x in a for x in d)
            f=[x for x in d if -x not in a]
            if not f:
                assert j==len(hints)-1
                done=True
                break
            assert len(f)==1
            a.add(f[0])
        assert done
        db.append(clause)
    assert steps[-1][0]==[]
def lit(x):
    return f"({abs(x)-1}, {'true' if x>0 else 'false'})"
def ls(x):
    return "["+", ".join(map(str,x))+"]"
prior.update([564,622])
assert len(prior)==674
audit=json.loads((dest/"six-replay.json").read_text())
assert audit["prior_candidate"]==len(prior)
assert audit["formula_blob"]==blob(read("inputs/formula.cnf"))
assert audit["tree_blob"]==blob(read("frontier/historical-cover/HistoricalCover.lean"))
modules=[]
seen=set()
for row in audit["records"]:
    n=row["initial_index"]
    prefix=f"frontier/historical-cover/initial-cases/initial-{n:02d}"
    raw=read(prefix+".json.gz")
    receipt=read(prefix+".receipt")
    assert blob(raw)==row["certificate_blob"]
    assert blob(receipt)==row["receipt_blob"]
    rr=json.loads(receipt)
    rec=json.loads(gzip.decompress(raw))
    assert rr["original_refuted"] and rr["historical_initial_index"]==n==rec["historical_initial_index"]
    assert hashlib.sha256(raw).hexdigest()==rr["independent_check"]["compressed_sha256"]
    g=rec["cube"]
    assert g==rr["signed_guard"] and len(set(map(abs,g)))==len(g)
    i=idx[tuple(sorted(g))]
    assert i==row["terminal_id"] and i not in prior and i not in seen
    seen.add(i)
    assert rec["original_clauses"]==len(orig)
    steps=rec["steps"]
    assert len(steps)==row["steps"]==rr["independent_check"]["rows"]
    assert sum(len(h) for _,h in steps)==row["hints"]==rr["independent_check"]["hints"]
    assert all(c for c,_ in steps[:-1])
    replay(orig+[[l] for l in g],steps)
    cut=len(orig)+len(g)
    used=sorted({h for _,hs in steps for h in hs if h<=cut})
    assert len(used)==row["base_used"]
    remap={h:j+1 for j,h in enumerate(used)}
    remap.update({cut+j:len(used)+j for j in range(1,len(steps)+1)})
    compact=[(c,[remap[h] for h in hs]) for c,hs in steps]
    replay([orig[h-1] if h<=len(orig) else [g[h-len(orig)-1]] for h in used],compact)
    origins=[geo[h-1][0] if h<=len(orig) else ".guard "+lit(g[h-len(orig)-1]) for h in used]
    trace=ls("("+ls(map(lit,c))+", "+ls(h)+")" for c,h in compact)
    entry="  ⟨"+ls(map(lit,reversed(guards[i])))+", "+ls(origins)+", "+trace+"⟩"
    name=f"InitialCase{n:02d}"
    source=f"""import HistoricalMultiCore

namespace Green17Bridge.Historical.{name}
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Multipath := [
{entry}
]

theorem provenance : entries.all Multipath.hasOrigins = true := by decide +kernel
theorem replays : entries.all Multipath.replays = true := by decide +kernel
def guards := entries.map Multipath.guard
theorem excludes : ∀ cube ∈ guards, ExcludesCube counterexampleCNF cube := by
  exact exclude_multipath_group entries provenance replays
end Green17Bridge.Historical.{name}
#print axioms Green17Bridge.Historical.{name}.excludes
"""
    target=dest/(name+".lean")
    encoded=source.encode()
    if target.exists():
        assert target.read_bytes()==encoded
    elif "--emit" in sys.argv:
        target.write_bytes(encoded)
    modules.append(dict(name=name+".lean",ids=[i],blob=blob(encoded),sha256=hashlib.sha256(encoded).hexdigest()))
    print("replayed",n,i,row["steps"],row["hints"],flush=True)
assert seen==set(audit["new_ids"]) and len(prior|seen)==680
manifest=dict(source_pin=audit["source_pin"],candidate_union=680,remaining=1511,new_ids=sorted(seen),modules=modules,kernel_verdict=None,root_proved=False)
encoded=(json.dumps(manifest,indent=2)+"\n").encode()
target=dest/"replay-manifest.json"
if target.exists():
    assert target.read_bytes()==encoded
elif "--emit" in sys.argv:
    target.write_bytes(encoded)
print("initial cases independently replayed",sorted(seen),flush=True)
