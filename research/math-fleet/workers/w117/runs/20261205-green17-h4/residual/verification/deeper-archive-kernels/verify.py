"""Reconstruct and independently replay the exact eleven archived original proofs.
Run: python3 verification/deeper-archive-kernels/verify.py from residual.
No SAT solving, no Lean verdict inferred from this script.
"""
import gzip, hashlib, json, pathlib, re
root=pathlib.Path(__file__).resolve().parents[2]
dest=pathlib.Path(__file__).resolve().parent
m=json.loads((dest/"replay-manifest.json").read_text())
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
assert len(prior)==m["prior_count"]==648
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
entries={}
for row in m["records"]:
    raw=read(row["path"])
    assert blob(raw)==row["blob"]
    assert hashlib.sha256(raw).hexdigest()==row["compressed_sha256"]
    r=json.loads(gzip.decompress(raw))
    assert r["original_clauses"]==len(orig)
    assert pathlib.Path(row["path"]).name==f'{r["cohort"]}-{r["source_index"]:04d}.json.gz'
    g,steps=r["cube"],r["steps"]
    i=idx[tuple(sorted(g))]
    assert i==row["id"] and i not in prior and i not in entries
    assert len(set(map(abs,g)))==len(g)
    assert len(steps)==row["steps"] and sum(len(h) for _,h in steps)==row["hints"]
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
    entries[i]="  ⟨"+ls(map(lit,reversed(guards[i])))+", "+ls(origins)+", "+trace+"⟩"
    print("replayed",i,row["steps"],row["hints"])
assert sorted(entries)==sorted(m["new_ids"])
assert len(prior|set(entries))==m["candidate_union"]==659
assert 2191-m["candidate_union"]==m["residual"]
for module in m["modules"]:
    raw=(dest/module["name"]).read_bytes()
    assert blob(raw)==module["blob"]
    text=raw.decode()
    expected=",\n".join(entries[i] for i in module["ids"])
    actual=text.split("def entries : List Multipath := [\n",1)[1].split("\n]\n",1)[0]
    assert actual==expected,module["name"]
    print(module["name"],hashlib.sha256(raw).hexdigest())
print("independent numerical verification: 11 original and compact proofs; 659 candidate union")
