"""Certify all candidates in the fourth shell's squared-axis partition."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
import os
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
spec=spec_from_file_location("shell",HERE/"prove-whole-prime-square-shell.py")
shell=module_from_spec(spec);spec.loader.exec_module(shell)
curves=shell.curves
OUT=Path("receipt");OUT.mkdir(exist_ok=True)
def read(p):return json.loads(p.read_bytes())
def verify(cert,p):
    assert int(cert["prime"])==p
    cur=p
    for t in cert["links"]:
        n,q,a,b,x,y=(int(t[key]) for key in ["n","q","a","b","x","y"])
        assert n==cur
        curves.link(n,q,a,b,x,y);cur=q
    assert int(cert["leaf"])==cur
    curves.verify_lucas(cur,cert["lucas"])
    return len(cert["links"])
def convert(raw,p):
    cur=p;links=[]
    for n,t,s,a,point in raw:
        n,t,s,a=map(int,(n,t,s,a));x,y=map(int,point);order=n+1-t
        assert n==cur and t*t<4*n and s>0 and order%s==0
        q=order//s;b=(y*y-x**3-a*x)%n
        pt=curves.affine(n,a,b,(x%n,y%n),s);assert pt is not None
        links.append(curves.link(n,q,a,b,*pt));cur=q
    assert 1<cur<2**64
    leaves={};curves.make_lucas(cur,leaves);curves.verify_lucas(cur,leaves)
    return {"prime":str(p),"links":links,"leaf":str(cur),"lucas":leaves}
root=next(r for r in read(HERE/"proth-simultaneous.json") if r["B"]==128)
m=int(root["m"]);sq=m*m
assert m==int(root["k"])*2**root["a"]+1 and 0<int(root["k"])<2**root["a"] and pow(root["w"],(m-1)//2,m)==m-1
f=[0,1]
while f[-1]<=sq:f.append(f[-1]+f[-2])
plan=[]
for line in (HERE/"fourth-shell-axis/squared-alone-complete-screen.txt").read_text().splitlines():
    j,t,D,p,_=map(int,line.split())
    if not t:continue
    assert j>=2 and t>=2 and j!=t and f[j]%2==f[t]%2 and f[t]**2-f[j]**2==D!=0 and p==sq-D and p>2 and p%2
    plan.append((j,t,D,p))
assert len(plan)==len(set(row[3] for row in plan))==551
base=read(HERE/"fourth-shell-axis/squared-only-exact-707184.json")
weights={int(t["p"]):t["count"] for t in base["candidate_counts"]}
assert set(weights)=={r[3] for r in plan} and sum(weights.values())==707184
group_size=3;blocks=(len(plan)+group_size-1)//group_size;assert blocks==184
if sys.argv[1]=="build":
    slot,total=map(int,sys.argv[2:4]);assert 0<=slot<total
    earlier={}
    for file in (HERE/"whole-shell-B128-native").glob("shell-B128-block-*.json"):
        assert len(read(file))==1
        t=read(file)[0]["certificate"];earlier[int(t["prime"])]=t
    assert len(earlier)==21
    for ix in range(slot,blocks,total):
        result=[]
        for j,t,D,p in plan[group_size*ix:group_size*(ix+1)]:
            cached=HERE/"fourth-shell-axis"/f"squared-{j:04d}.json"
            if p in earlier:cert=earlier[p];route="previous native certificate"
            elif cached.is_file():
                row=read(cached);assert int(row["prime"])==p and row["index"]==j and row["alternative"]==t
                cert=convert(row["raw_PARIGP_steps"],p);route="previous raw PARI vector"
            else:
                raw=OUT/f"raw-fourth-axis-{j:04d}.txt";raw.unlink(missing_ok=True)
                cert=curves.certify(p,raw);route="new native PARI generation"
            links=verify(cert,p)
            result.append({"index":j,"alternative":t,"D":str(D),"generation":route,"validated_links":links,"certificate":cert,"assigned_inputs":weights[p]})
        dest=OUT/f"axis-B128-squared-block-{ix:03d}.json"
        dest.write_text(json.dumps(result,separators=(",",":"))+"\n",encoding="utf-8")
        print(dest.name,len(result),sum(v["assigned_inputs"] for v in result),flush=True)
        if os.environ.get("GH_TOKEN"):shell.persist(dest,"whole-shell-B128-native")
elif sys.argv[1]=="join":
    incoming=Path(sys.argv[2]);files=sorted(incoming.glob("axis-B128-squared-block-*.json"))
    assert len(files)==blocks
    found={};hashes={};links=0
    for i,fp in enumerate(files):
        assert fp.name==f"axis-B128-squared-block-{i:03d}.json"
        rows=read(fp);assert len(rows)==len(plan[group_size*i:group_size*(i+1)])
        hashes[fp.name]=sha256(fp.read_bytes()).hexdigest()
        for row,(j,t,D,p) in zip(rows,plan[group_size*i:group_size*(i+1)]):
            assert j not in found and row["index"]==j and row["alternative"]==t and int(row["D"])==D and int(row["certificate"]["prime"])==p
            assert row["assigned_inputs"]==weights[p] and row["validated_links"]==len(row["certificate"]["links"])>0
            found[j]=(t,p);links+=row["validated_links"]
    winners=set();table=sha256();actual={};pairs=0
    for j in range(2,len(f)):
        y=f[j]**2
        if y+1>2*m:break
        for i in range(2,len(f)):
            u=f[i]+y
            if u>2*m:break
            if not(f[i]%2 or f[j]%2):continue
            pairs+=1
            if j not in found or u in winners:continue
            t,p=found[j];n=sq+u
            assert (f[i]%2 or f[t]%2) and n==p+f[i]+f[t]**2 and sq<n<(m+1)**2
            winners.add(u);actual[p]=actual.get(p,0)+1
            table.update(f"{u},{i},{j},{i},{t},{p}\n".encode())
    assert pairs==902973 and len(winners)==707184 and actual==weights
    assert table.hexdigest()==base["witness_sha256_in_j_then_i_order"]
    receipt={"root":str(m),"eligible_inputs":902023,"given_pairs":pairs,"covered":len(winners),"remaining":902023-len(winners),
             "certified_primes":len(found),"elliptic_links_replayed_in_matrix":links,"witness_sha256":table.hexdigest(),
             "run":os.environ.get("GITHUB_RUN_ID"),"input_files":hashes,"exit":0}
    out=OUT/"fourth-squared-axis-verified.json";out.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(receipt),flush=True)
    if os.environ.get("GH_TOKEN"):shell.persist(out,"whole-shell-B128-native")
else:raise ValueError("build or join")
