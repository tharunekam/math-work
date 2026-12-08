"""Replay the fourth shell's original translations independently of the prime checker."""
from hashlib import sha256
from pathlib import Path
import json, sys
d=Path(sys.argv[1]);out=Path(sys.argv[2])
roots=json.loads((d/"proth-simultaneous.json").read_bytes())
root=next(r for r in roots if r["B"]==128);m=int(root["m"]);sq=m*m
assert 0<int(root["k"])<2**root["a"] and m==int(root["k"])*2**root["a"]+1
assert pow(root["w"],(m-1)//2,m)==m-1
groups=next(r["groups"] for r in json.loads((d/"prime-residual-candidates.json").read_bytes())["roots"] if r["B"]==128)
D=[int(g["displacement"]) for g in groups];P=[int(g["r"]) for g in groups]
files=sorted((d/"whole-shell-B128-native").glob("shell-B128-block-*.json"))
assert len(files)==len(groups)==21
certs=[]
for i,file in enumerate(files):
    data=json.loads(file.read_bytes());assert len(data)==1 and data[0]["index"]==i
    cert=data[0]["certificate"];assert int(cert["prime"])==P[i]==sq-D[i] and P[i]>2 and P[i]%2
    certs.append({"index":i,"source":file.name,"prime":str(P[i]),"sha256":sha256(file.read_bytes()).hexdigest(),"links":len(cert["links"])})
cap=2*m+max(D);f=[0,1]
while f[-1]<=cap:f.append(f[-2]+f[-1])
pool=set();given=0
for j in range(2,len(f)):
    y=f[j]**2
    if y+1>cap:break
    for i in range(2,len(f)):
        x=f[i];u=x+y
        if u>cap:break
        if not ((x|f[j])&1):continue
        if u<=2*m:given+=1
        pool.add(u)
first=[0]*21;extra=set();domain=0;winner=[]
for u in pool:
    if u>2*m:continue
    domain+=1
    for i,v in enumerate(D):
        if u+v in pool:
            first[i]+=1;winner.append((u,i))
            if u<=128:extra.add(u)
            break
hard={v["u"] for g in groups for v in g["rows"]}
assert domain==902023 and len(extra)==37 and extra==hard
if len(sys.argv)>3:
    Path(sys.argv[3]).write_text("".join(f"{u},{i}\n" for u,i in sorted(winner)))
h=sha256()
for u,i in sorted(winner):h.update(f"{u},{i}\n".encode())
record={"root":str(m),"domain":domain,"eligible_pairs":given,"coverage":len(winner),"fixed_37_all_covered":True,"allocation":first,"allocated_witness_digest":h.hexdigest(),"native_prime_generation_jobs":[147225066084,147225066438],"input_blocks":certs,"total_native_elliptic_links":sum(c["links"] for c in certs),"arithmetic_exit":0}
out.write_text(json.dumps(record,indent=2)+"\n")
print("full domain",domain,"actual prime-covered",len(winner),"initial",len(extra),"prime certificates",len(certs),"links",record["total_native_elliptic_links"],flush=True)
