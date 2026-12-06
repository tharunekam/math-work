"""Independently reconcile all newly available historical original-CNF archives.
Only exact signed guards outside V6 are emitted; no SAT solving or kernel verdict.
Run with --emit from any directory on a pinned W117 checkout.
"""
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
# Bind the two foreground-verified candidates to their existing, immutable Lean source.
existing=dest/"ArchiveBeyond00.lean"
old_source=existing.read_text()
old_manifest=json.loads(old_source.split("exact signed tree binding.\n",1)[1].split("\n-/",1)[0])
assert old_manifest["new_ids"]==[564,622] and old_manifest["prior_count"]==672
first_paths=[x["path"] for x in old_manifest["records"]]
files=sorted((root/"frontier/historical-cover/terminal-certificates").glob("*.json.gz"))
paths=first_paths+[str(p.relative_to(root)) for p in files if str(p.relative_to(root)) not in first_paths]
entries={}
records=[]
duplicate=[]
for path in paths:
    raw=read(path)
    r=json.loads(gzip.decompress(raw))
    assert r["original_clauses"]==len(orig)
    assert pathlib.Path(path).name==f'{r["cohort"]}-{r["source_index"]:04d}.json.gz'
    g,steps=r["cube"],r["steps"]
    i=idx[tuple(sorted(g))]
    assert len(set(map(abs,g)))==len(g)
    if i in prior or i in entries:
        duplicate.append({"path":path,"id":i,"blob":blob(raw)})
        continue
    replay(orig+[[l] for l in g],steps)
    cut=len(orig)+len(g)
    used=sorted({h for _,hs in steps for h in hs if h<=cut})
    remap={h:j+1 for j,h in enumerate(used)}
    remap.update({cut+j:len(used)+j for j in range(1,len(steps)+1)})
    compact=[(c,[remap[h] for h in hs]) for c,hs in steps]
    replay([orig[h-1] if h<=len(orig) else [g[h-len(orig)-1]] for h in used],compact)
    origins=[geo[h-1][0] if h<=len(orig) else ".guard "+lit(g[h-len(orig)-1]) for h in used]
    trace=ls("("+ls(map(lit,c))+", "+ls(h)+")" for c,h in compact)
    entries[i]="  ⟨"+ls(map(lit,reversed(guards[i])))+", "+ls(origins)+", "+trace+"⟩"
    row=dict(id=i,path=path,blob=blob(raw),steps=len(steps),hints=sum(len(h) for _,h in steps),base_used=len(used))
    if path in first_paths:
        assert row==next(x for x in old_manifest["records"] if x["path"]==path)
    row["compressed_sha256"]=hashlib.sha256(raw).hexdigest()
    records.append(row)
    print("replayed",i,path,row["steps"],row["hints"],flush=True)
assert list(entries)[:2]==[564,622] and not (prior & set(entries))
groups=[[564,622]]
g=[]
cost=0
for row in records[2:]:
    if g and cost+row["steps"]>600:
        groups.append(g)
        g=[]
        cost=0
    g.append(row["id"])
    cost+=row["steps"]
if g:
    groups.append(g)
modules=[]
for k,ids in enumerate(groups):
    name=f"ArchiveBeyond{k:02d}"
    body=",\n".join(entries[i] for i in ids)
    source=f"""import HistoricalMultiCore

namespace Green17Bridge.Historical.{name}
open Green17Bridge.Sparse
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entries : List Multipath := [
{body}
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
    if k==0:
        # Strip only the fixed manifest comment before exact source comparison.
        assert re.sub(r"/-!.*?-/\n","",old_source,count=1,flags=re.S)==source
        encoded=old_source.encode()
    else:
        encoded=source.encode()
    if target.exists():
        assert target.read_bytes()==encoded
    elif "--emit" in sys.argv:
        target.write_bytes(encoded)
    modules.append(dict(name=name+".lean",ids=ids,blob=blob(encoded),sha256=hashlib.sha256(encoded).hexdigest()))
source_pin=os.environ.get("GITHUB_SHA") or subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
manifest=dict(source_pin=source_pin,cnf_blob=m["cnf_blob"],tree_blob=m["tree_blob"],prior_count=672,
              prior_manifest_blobs={p:blob(read(p)) for p in [
                  "verification/composition/parent-union-v3.json",
                  "verification/deeper-five-guard-lift.json",
                  "verification/deeper-kernels/manifest.json",
                  "verification/deeper-archive-kernels/replay-manifest.json",
                  "verification/archive-next-kernels/replay-manifest.json"]},
              new_ids=sorted(entries),candidate_union=len(prior|set(entries)),residual=2191-len(prior|set(entries)),
              source_files=len(paths),already_represented=duplicate,records=records,modules=modules,
              steps=sum(r["steps"] for r in records),hints=sum(r["hints"] for r in records),
              kernel_verdict=None,root_proved=False)
encoded=(json.dumps(manifest,indent=2)+"\n").encode()
target=dest/"replay-manifest.json"
if target.exists():
    assert target.read_bytes()==encoded
elif "--emit" in sys.argv:
    target.write_bytes(encoded)
print("independent numerical reconciliation",json.dumps({k:manifest[k] for k in ("candidate_union","residual","steps","hints","source_files")}),flush=True)
