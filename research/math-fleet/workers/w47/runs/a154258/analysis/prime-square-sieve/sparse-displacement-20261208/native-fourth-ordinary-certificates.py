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
root=next(r for r in read(HERE/"proth-simultaneous.json") if r["B"]==128)
m=int(root["m"]);sq=m*m
assert m==int(root["k"])*2**root["a"]+1 and 0<int(root["k"])<2**root["a"] and pow(root["w"],(m-1)//2,m)==m-1
f=[0,1]
while f[-1]<=sq:f.append(f[-1]+f[-2])

# Windows checkout may expand the single terminal LF to CRLF. Accept only
# the exact pinned SHA256 after reversing that specific transport conversion.
# Do not hash a reserialized JSON value or bypass the source identity check.
summary=read(HERE/"partial-B128-two-coordinate/complete-one-coordinate-summary.json")
screen_bytes=(HERE/"partial-B128-two-coordinate/complete-one-coordinate-screens.json").read_bytes()
expected=summary["compact_axes_sha256"]
if sha256(screen_bytes).hexdigest()!=expected:
    assert b"\r\n" in screen_bytes, "unexpected screen digest without CRLF"
    screen_bytes=screen_bytes.replace(b"\r\n",b"\n")
assert sha256(screen_bytes).hexdigest()==expected, "screen bytes do not match pinned LF source"
screen=json.loads(screen_bytes)
plan=[]
for i,s,_ in screen["ordinary"]["rows"]:
    if s==0:continue
    assert i>=2 and s>=2 and i!=s and f[i]%2==f[s]%2 and f[i]+1<=2*m
    d=f[s]-f[i]; p=sq-d
    assert d!=0 and p>2 and p%2
    plan.append((i,s,d,p))
squared={sq+f[j]**2-f[t]**2 for j,t,_ in screen["squared"]["rows"] if t}
assert len(plan)==len({r[3] for r in plan})==1249 and len(squared)==551
assert not({r[3] for r in plan}&squared)
size=5
blocks=(len(plan)+size-1)//size
if sys.argv[1]=="build":
    slot,total=map(int,sys.argv[2:4])
    assert 0<=slot<total
    existing={}
    for path in (HERE/"whole-shell-B128-native").glob("shell-B128-block-*.json"):
        for row in read(path):
            cert=row["certificate"];existing[int(cert["prime"])]=cert
    assert len(existing)==21
    for ix in range(slot,blocks,total):
        rows=[]
        for i,s,d,p in plan[ix*size:(ix+1)*size]:
            if p in existing:
                cert=existing[p]
            else:
                raw=OUT/f"raw-ordinary-{i:04d}.txt"
                raw.unlink(missing_ok=True)
                cert=curves.certify(p,raw)
            links=verify(cert,p)
            rows.append({"index":i,"alternative":s,"D":str(d),"validated_links":links,"certificate":cert})
        dest=OUT/f"axis-B128-ordinary-block-{ix:03d}.json"
        dest.write_bytes((json.dumps(rows,separators=(",",":"))+"\n").encode())
        print(dest.name,len(rows),flush=True)
        if os.environ.get("GH_TOKEN"):shell.persist(dest,"whole-shell-B128-native")
elif sys.argv[1]=="join":
    incoming=Path(sys.argv[2]);found={};hashes={};links=0
    for ix in range(blocks):
        file=incoming/f"axis-B128-ordinary-block-{ix:03d}.json";rows=read(file)
        hashes[file.name]=sha256(file.read_bytes()).hexdigest()
        required=plan[size*ix:size*(ix+1)]
        assert len(rows)==len(required)
        for (i,s,d,p),z in zip(required,rows):
            assert (z["index"],z["alternative"],int(z["D"]),int(z["certificate"]["prime"]))==(i,s,d,p)
            assert z["validated_links"]==len(z["certificate"]["links"])>0 and i not in found
            found[i]=(s,p);links+=z["validated_links"]
    assert len(found)==1249
    unique=set();winners=set();hist=0;table=sha256()
    for i in range(2,len(f)):
        if f[i]+1>2*m:break
        for j in range(2,len(f)):
            u=f[i]+f[j]**2
            if u>2*m:break
            if not (f[i]%2 or f[j]%2):continue
            hist+=1;unique.add(u)
            if i not in found or u in winners:continue
            s,p=found[i];assert sq+u==p+f[s]+f[j]**2 and sq<sq+u<(m+1)**2 and (f[s]%2 or f[j]%2)
            winners.add(u);table.update(f"{u},{i},{j},{s},{p}\n".encode())
    assert len(unique)==902023 and hist==902973
    receipt={"root":str(m),"original_pairs":hist,"original_offsets":len(unique),"covered":len(winners),"primes":len(found),"elliptic_links_in_accepted_matrix":links,"winner_sha256":table.hexdigest(),"input_sha256":hashes,"github_run":os.environ.get("GITHUB_RUN_ID"),"exit":0}
    dest=OUT/"fourth-ordinary-axis-verified.json";dest.write_bytes((json.dumps(receipt,indent=2)+"\n").encode())
    print(receipt["covered"],flush=True)
    if os.environ.get("GH_TOKEN"):shell.persist(dest,"whole-shell-B128-native")
else:raise ValueError("build or join")
