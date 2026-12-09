"""Reconstruct the original cyclic inputs and audit a literal-only Lean pilot."""
import hashlib, json, os, pathlib, re, subprocess, sys
P=pathlib.Path
worker,formal,predecessor,out=map(lambda p:P(p).resolve(),sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
root=worker/"research/math-fleet/workers/w866"
folder=root/"envelope/literal-pilot"
data=json.loads((folder/"coordinates.json").read_text())
def git(path,*args):
    return subprocess.check_output(["git","-C",str(path),*args],text=True).strip()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
sources=root/"envelope/lean"
for name,blob in data["source_blobs"].items():
    assert git(worker,"hash-object",str(sources/(name+".lean")))==blob
bases={}
for name in ["EnvelopeBases0","EnvelopeBases144"]:
    for name2,coords in re.findall(r"def (base\w+) : List ℕ := \[([^\]]*)\]",(sources/(name+".lean")).read_text()):
        bases[name2]=list(map(int,re.findall(r"\d+",coords)))
orders=re.findall(r"marks (base\w+) (\d+) (\d+) (\d+) (\d+)\)",(sources/"EnvelopeOrders100.lean").read_text())
assert len(orders)==len(data["rows"])==12
for row, (base,mod,d,start,n) in zip(data["rows"],orders):
    mod,d,start,n=map(int,(mod,d,start,n))
    assert (base,mod,d,start,n)==(row["base"],row["modulus"],row["dilation"],row["start"],row["order"])
    original=sorted((x*d)%mod for x in bases[base])
    cyclic=original+[x+mod for x in original]
    a=cyclic[start:start+n]
    marks=[x-a[0]+1 for x in a]
    assert marks==row["marks"] and len(marks)==n and marks[-1]<=(n-row["gain"])**2
    assert marks==sorted(set(marks))
    sums=sorted(x+y for i,x in enumerate(marks) for y in marks[i:])
    diffs=sorted(y-x for i,x in enumerate(marks) for y in marks[i+1:])
    assert all(x<y for x,y in zip(sums,sums[1:])) and all(x<y for x,y in zip(diffs,diffs[1:]))
    assert len(sums)==row["sums"] and len(diffs)==row["differences"]
    assert f"def marks{n} : List ℕ := [{', '.join(map(str,marks))}]" in (folder/"LiteralPilot.lean").read_text()
receipt={"source":git(worker,"rev-parse","HEAD"),"original_inputs":data["source_blobs"],"integer_replay":{"orders":12,"sums":sum(r["sums"] for r in data["rows"]),"differences":sum(r["differences"] for r in data["rows"])},"lean":subprocess.check_output(["lean","--version"],text=True).strip(),"formal":git(formal,"rev-parse","HEAD"),"mathlib":git(formal/".lake/packages/mathlib","rev-parse","HEAD"),"predecessor":git(predecessor,"rev-parse","HEAD"),"checks":[]}
assert receipt["formal"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert receipt["mathlib"]=="0df444a360eaa60ab8c11dca51a86af692955474"
assert receipt["predecessor"]=="efc9ee8a0ed9a62b872e402a3a81a144dfc70920"
assert "4.33.1" in receipt["lean"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["lean"]
def save(): (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
save()
oleans=out/"oleans";oleans.mkdir(exist_ok=True)
env=dict(os.environ)
env["LEAN_PATH"]=os.pathsep.join(map(str,[oleans,formal/".lake/build/lib/lean"]+[p/".lake/build/lib/lean" for p in sorted((formal/".lake/packages").iterdir()) if p.is_dir()]))
env["LEAN_NUM_THREADS"]="1"
prior=predecessor/"research/math-fleet/workers/w91/runs/20261205-erdos30/lower/prime-row-stress"
for path in [prior/"SortedSidonCertificate.lean",prior/"RowSidonCertificate.lean",root/"rulers/CropBounds.lean",root/"envelope/EnvelopeBounds.lean",sources/"EnvelopeProfile.lean",folder/"LiteralPilot.lean"]:
    cmd=["lean","-j1","-M6144","--root="+str(path.parent),"-o",str(oleans/(path.stem+".olean")),str(path)]
    run=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (out/(path.stem+".log")).write_text(run.stdout)
    receipt["checks"].append({"module":path.stem,"source_sha256":sha(path),"command":cmd,"exit":run.returncode,"stdout":run.stdout})
    save()
    print(run.stdout,end="")
    assert run.returncode==0 and not re.search(r"(?:warning|error):",run.stdout,re.I)
    receipt["checks"][-1]["olean_sha256"]=sha(oleans/(path.stem+".olean"))
    save()
    if path.stem=="LiteralPilot":
        for row in data["rows"]:
            name=f"W866.RulerEnvelope.LiteralPilot.order{row['order']}"
            m=re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",run.stdout,re.S)
            assert m and set(a.strip() for a in m[1].split(",") if a.strip())<={"propext","Classical.choice","Quot.sound"}
receipt["status"]="pilot_passed"
save()
