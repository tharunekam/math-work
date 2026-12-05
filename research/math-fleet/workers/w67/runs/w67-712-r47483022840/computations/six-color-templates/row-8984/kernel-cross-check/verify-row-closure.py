"""Rehash the exact source/OLean closure of the final row 8984 theorem."""
import hashlib, io, json, re, subprocess, tarfile
BASE="fc4edf297d090362903275efe784f658a88189c5"
DELTA="e1c3d7f191ecaa57728cb96bd4124c93bd61f11a"
TREE="006bd33befee4fc042c1239ecf46c7aac4bb2286"
def git(*args):
    return subprocess.check_output(["git","--git-dir=objects.git",*args])
def sha(b):
    return hashlib.sha256(b).hexdigest()
def blob(b):
    return hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()
def unpack(b):
    z=subprocess.check_output(["zstd","-dq","-c"],input=b)
    with tarfile.open(fileobj=io.BytesIO(z)) as tar:
        d={}
        for f in tar:
            if f.isfile():
                p=f.name.removeprefix("./")
                assert p not in d and not p.startswith("/") and ".." not in p.split("/")
                d[p]=tar.extractfile(f).read()
        return d
def get_pack(oid,expected):
    b=git("cat-file","blob",oid)
    assert sha(b)==expected and blob(b)==oid
    return unpack(b)

sources={}
for line in git("ls-tree","-r","-z",TREE).decode().strip("\0").split("\0"):
    meta,path=line.split("\t",1)
    assert re.fullmatch(r"FleetHelpers/\w+\.lean",path)
    sources[path[13:-5]]=meta.split()[2]
assert len(sources)==133
found={}; dependencies={}
def consume(d,items,component):
    for n,v in items.items():
        if n not in sources or v["source"]!=sources[n]:
            continue
        p="FleetHelpers/"+n
        s=d["sources/"+p+".lean"]; o=d[p+".olean"]
        assert v["exit"]==0 and "-DwarningAsError=true" in v["command"]
        assert blob(s)==sources[n] and git("cat-file","blob",sources[n])==s
        assert sha(o)==v["olean_sha256"]
        if n in found:
            assert found[n]["olean_sha256"]==sha(o)
            continue
        found[n]={"source":sources[n],"olean_sha256":sha(o),"component":component}
        dependencies[n]=re.findall(r"^(?:public )?import FleetHelpers\.(\w+)",s.decode(),re.M)
base=get_pack(BASE,"beea722b75ccca9b9dc00d514dfe17f0bf0d1af771fce390ad2811ad405a0dd7")
base_rec=json.loads(base["receipt.json"])
consume(base,base_rec["sources"],"base")
base_count=len(found); del base
delta=get_pack(DELTA,"ad911888f53658cde2cb6a288f17677765fe21afc1efb8fc80980a4fecdc89d0")
consumed_indices=set(); audit_rows=[]; nsec=0.0; slowest=[]
for part,stats in sorted(json.loads(delta["batches.json"]).items()):
    b=delta[part]
    assert sha(b)==stats["sha256"] and blob(b)==stats["git"] and len(b)==stats["bytes"]
    d=unpack(b); original=d["receipt.json"]; j=json.loads(original)
    assert j["audit"]["exit"]==0 and j["source_tree"]=="d2f2a585f8316f64935425cf551529c57354d0e5"
    consume(d,j["sources"],part)
    ex=[]
    for i in range(j["lower"],j["upper_exclusive"]):
        k=f"{i:02d}"; decl="FleetHelpers.Row8984.Cell"+k+".good0"
        assert i not in consumed_indices
        assert "'"+decl+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in j["audit"]["stdout"]
        assert "Row8984Cell"+k in j["sources"]
        tm=j["sources"]["Row8984Cell"+k]["elapsed"]
        nsec+=tm;slowest.append((tm,i)); consumed_indices.add(i); ex.append(decl)
    assert ex==j["exports"]
    audit_rows.append(dict(start=j["lower"],stop=j["upper_exclusive"],receipt=blob(original),
                           batch_git=blob(b),batch_sha256=sha(b)))
assert consumed_indices==set(range(66))
wrapper={p.split("/")[-1][:-5]:json.loads(b) for p,b in delta.items() if p.startswith("records/")}
consume(delta,wrapper,"delta")
seen=set()
def visit(n):
    if n in seen: return
    seen.add(n)
    for dep in dependencies[n]: visit(dep)
visit("Row8984Result")
assert set(sources)==set(found)==seen
s=delta["FullRow-receipt.json"]; j=json.loads(s)
assert blob(s)=="0bbdad47071589504d0b3a779e8f1ebfbb9ca3f0" and j["audit"]["exit"]==0
assert j["exports"]==["FleetHelpers.Row8984."+t for t in ["rank_cast","on_diffuse_simplex","all_chambers","stationary_upper"]]
assert all("'"+x+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in j["audit"]["stdout"] for x in j["exports"])
print(json.dumps({"tree":TREE,"base":BASE,"delta":DELTA,"lean":base_rec["lean"],"mathlib":base_rec["mathlib"],
                  "exact_transitive_sources_and_oleans":len(found),"from_base":base_count,"from_delta":len(found)-base_count,
                  "cell_source_compiler_seconds":round(nsec,3),"slowest_cell":max(slowest)[1],
                  "slowest_cell_seconds":max(slowest)[0],"separate_cell_axiom_audits":len(consumed_indices),
                  "combined_final_audit":blob(s),"exports":j["exports"],"batches":audit_rows},indent=2))
