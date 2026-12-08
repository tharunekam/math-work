"""Generate and fully replay the 144-digit shell or 298-digit-root original witnesses."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import os
import sys

HERE = Path(__file__).resolve().parent
OUT = Path("receipt")
spec = spec_from_file_location("shell", HERE / "prove-whole-prime-square-shell.py")
shell = module_from_spec(spec)
spec.loader.exec_module(shell)
curves = shell.curves

def read(path):
    return json.loads(path.read_bytes())

def rows(directory, pattern):
    for path in sorted(directory.glob(pattern)):
        yield from read(path)

def setup(B):
    if B == 64:
        directory = HERE / "whole-shell-B64-palette"
        m = read(directory / "manifest.json")
        vals = [item["p"] for path in m["parts"] for item in read(directory / path)]
        assert len(vals) == len(set(vals)) == m["candidates"] == 5541
        return m["root"], vals
    assert B == 128
    root = next(r for r in read(HERE / "proth-simultaneous.json") if r["B"] == B)
    pool = next(r for r in read(HERE / "prime-residual-candidates.json")["roots"] if r["B"] == B)
    vals = [g["r"] for g in pool["groups"]]
    assert len(vals) == len(set(vals)) == 21 and root["m"] == pool["m"]
    return root, vals

def test_cert(cert, p):
    assert cert["prime"] == str(p)
    current = int(p)
    for entry in cert["links"]:
        n,q,a,b,x,y = (int(entry[k]) for k in ["n","q","a","b","x","y"])
        assert n == current
        curves.link(n,q,a,b,x,y)
        current = q
    assert cert["leaf"] == str(current)
    curves.verify_lucas(current, cert["lucas"])
    return len(cert["links"])

def generate(B, shard, total):
    root, vals = setup(B)
    size = 1 if B == 128 else 12
    blocks = (len(vals)+size-1)//size
    assert 0 <= shard < total
    OUT.mkdir(exist_ok=True)
    for block in range(shard, blocks, total):
        dest = OUT / f"shell-B{B}-block-{block:04d}.json"
        result = []
        for idx in range(block*size, min((block+1)*size,len(vals))):
            prime = int(vals[idx])
            raw = OUT / f"raw-{B}-{idx:04d}.txt"
            raw.unlink(missing_ok=True)
            cert = curves.certify(prime, raw)
            assert cert["prime"] == str(prime)
            result.append({"index":idx,"certificate":cert})
        dest.write_text(json.dumps(result,separators=(",",":"))+"\n", encoding="utf-8")
        print(dest.name,len(result),flush=True)
        if os.environ.get("GH_TOKEN"):
            shell.persist(dest, f"whole-shell-B{B}-native")

def original_arithmetic_64(root, vals):
    manifest = read(HERE / "whole-shell-B64-palette/manifest.json")
    m = int(root["m"]); sq = m*m; f = [0,1]
    while f[-1] <= sq: f.append(f[-1]+f[-2])
    axes = { (a["coordinate"],a["idx"]): a["hit"] for a in rows(HERE / "whole-shell-B64-axes","*-*.json") if a["hit"] }
    rest = {int(a["u"]):a for a in rows(HERE / "whole-shell-B64-individual","part-*.json")}
    index = {p:i for i,p in enumerate(vals)}
    by = {}; pairs = 0
    for j in range(2,len(f)):
        ss = f[j]**2
        if ss+1>2*m:break
        ja = axes.get(("squared",j))
        for i in range(2,len(f)):
            u=f[i]+ss
            if u>2*m:break
            if not (f[i]%2 or f[j]%2):continue
            pairs+=1
            ia=axes.get(("ordinary",i))
            rank=2 if ja else 1 if ia else 0
            if u in by and by[u][0]>=rank:continue
            if ja: by[u]=(rank,i,j,i,ja["alternative"],index[ja["p"]])
            elif ia: by[u]=(rank,i,j,ia["alternative"],j,index[ia["p"]])
            else: by[u]=(0,i,j,0,0,0)
    digest=sha256();counts=[0]*len(vals);used=set()
    for u in sorted(by):
        rank,i,j,s,t,idx = by[u]
        if not rank:
            a=rest[u];assert [i,j]==[a["i"],a["j"]]
            s,t,idx=a["s"],a["t"],index[a["p"]];used.add(u)
        n=sq+u;p=int(vals[idx])
        assert min(i,j,s,t)>=2 and (f[i]%2 or f[j]%2) and (f[s]%2 or f[t]%2)
        assert sq+f[i]+f[j]**2==n==p+f[s]+f[t]**2 and n>450 and n<(m+1)**2
        assert p>2 and p%2 and p!=sq
        counts[idx]+=1
        digest.update((",".join(map(str,[u,i,j,s,t,idx]))+"\n").encode())
    assert pairs==211599 and len(by)==211139 and len(used)==len(rest)==4674 and min(counts)>0
    assert digest.hexdigest()==manifest["ordered_witness_sha256"]
    return {"closed":len(by),"eligible_pairs":pairs,"given_offset_bounds":[2,str(2*m)],"table_sha256":digest.hexdigest()}

def original_arithmetic_128(root, vals):
    m=int(root["m"]);sq=m*m
    pool=next(r for r in read(HERE/"prime-residual-candidates.json")["roots"] if r["B"]==128)
    ds=[int(g["displacement"]) for g in pool["groups"]]
    cap=2*m+max(ds);f=[0,1]
    while f[-1]<=cap:f.append(f[-1]+f[-2])
    allshifts={}
    for j in range(2,len(f)):
        ss=f[j]**2
        if ss+1>cap:break
        for i in range(2,len(f)):
            u=f[i]+ss
            if u>cap:break
            if f[i]%2 or f[j]%2:allshifts.setdefault(u,(i,j))
    domain={u for u in allshifts if u<=2*m}
    assert len(domain)==902023
    small={u for u in domain if u<=128}
    given={v["u"] for g in pool["groups"] for v in g["rows"]}
    assert given==small and len(given)==37
    remain=set(domain);witness={}
    for idx,p0 in enumerate(vals):
        p=int(p0);D=ds[idx]
        assert p==sq-D and p%2 and 2<p<sq and D>128
        for u in list(remain):
            if u+D not in allshifts:continue
            i,j=allshifts[u];s,t=allshifts[u+D];n=sq+u
            assert min(i,j,s,t)>=2 and (f[i]%2 or f[j]%2) and (f[s]%2 or f[t]%2)
            assert p+f[s]+f[t]**2==n==sq+f[i]+f[j]**2 and 450<n<(m+1)**2
            witness[u]=(i,j,s,t,idx);remain.remove(u)
    assert not (small & remain)
    h=sha256()
    for u in sorted(witness):h.update((",".join(map(str,(u,*witness[u])))+"\n").encode())
    return {"closed":len(witness),"eligible_original_domain":len(domain),"remaining":len(remain),"all_37_radius128_inputs":True,"table_sha256":h.hexdigest()}

def replay(B, directory):
    root,vals=setup(B);m=int(root["m"]);power=2**root["a"];k=int(root["k"])
    assert m==power*k+1 and 0<k<power and k%2 and pow(root["w"],(m-1)//2,m)==m-1
    done=set();num_links=0;hashes={}
    for p in sorted(directory.glob(f"shell-B{B}-block-*.json")):
        hashes[p.name]=sha256(p.read_bytes()).hexdigest()
        for row in read(p):
            idx=row["index"];assert idx not in done and 0<=idx<len(vals)
            num_links+=test_cert(row["certificate"],vals[idx]);done.add(idx)
    assert done==set(range(len(vals)))
    result=(original_arithmetic_64 if B==64 else original_arithmetic_128)(root,vals)
    result.update({"B":B,"root":str(m),"proved_primes":len(done),"elliptic_links_replayed":num_links,
        "blocks":hashes,"source_pin":os.environ.get("SOURCE_PIN"),"github_run":os.environ.get("GITHUB_RUN_ID"),"exit":0})
    OUT.mkdir(exist_ok=True);path=OUT/f"full-native-B{B}-receipt.json"
    path.write_text(json.dumps(result,indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result),flush=True)
    if os.environ.get("GH_TOKEN"):shell.persist(path,f"whole-shell-B{B}-native")

if __name__=="__main__":
    cmd,B=sys.argv[1],int(sys.argv[2])
    if cmd=="build":generate(B,int(sys.argv[3]),int(sys.argv[4]))
    elif cmd=="replay":replay(B,Path(sys.argv[3]))
    else:raise ValueError(cmd)
