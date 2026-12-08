"""Screen and replay the 20,523 fourth-shell inputs left by both coordinate axes."""
from base64 import b64decode,b64encode
from hashlib import sha256
from pathlib import Path
from urllib.error import HTTPError,URLError
from urllib.parse import quote
from urllib.request import Request,urlopen
import json,os,subprocess,sys,time

directory=Path(__file__).resolve().parent
repo="tharunekam/math-work"
branch="research/math-fleet/w47"
prefix="research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/partial-B128-two-coordinate/cross-coordinate-blocks/"
size=256
def digest(raw):return sha256(raw).hexdigest()
pairs_path=directory/"remaining-index-pairs.tsv"
pairs_raw=pairs_path.read_bytes()
assert digest(pairs_raw)=="d7f3898b89e78ce7b1e8f1c8683a39865dd9de43affc98c4ee84cb85cca4d0cd"
pairs=[tuple(map(int,s.split())) for s in pairs_raw.splitlines()]
assert len(pairs)==20523
summary=json.loads((directory/"complete-one-coordinate-summary.json").read_bytes())
assert summary["covered_distinct_offsets"]==881500 and summary["remaining_distinct_offsets"]==len(pairs)
m=int(summary["root"]);sq=m*m;fib=[0,1]
while fib[-1]<=sq+2*m:fib.append(fib[-1]+fib[-2])
blocks=(len(pairs)+size-1)//size
def verify(k,raw):
    rows=[tuple(map(int,s.split())) for s in raw.splitlines()]
    start=k*size
    assert [v[0] for v in rows]==list(range(start,min(start+size,len(pairs))))
    good=[];fail=[]
    for idx,s,t,tests in rows:
        i,j=pairs[idx];u=fib[i]+fib[j]**2
        assert min(i,j)>=2 and (fib[i]%2 or fib[j]%2) and 0<u<=2*m and tests>=0
        if not s and not t:fail.append(idx);continue
        assert min(s,t)>=2 and i!=s and j!=t and max(s,t)<len(fib) and (fib[s]%2 or fib[t]%2) and tests>0
        p=sq+u-fib[s]-fib[t]**2
        assert p>2 and p%2 and p!=sq and sq<sq+u<(m+1)**2
        good.append((idx,i,j,s,t,p))
    return good,fail
def call(method,name,data=None):
    base="https://api.github.com/repos/"+repo+"/contents/"+quote(prefix+name,safe="/")
    if method=="GET":base+="?ref="+quote(branch,safe="")
    headers={"Accept":"application/vnd.github+json","User-Agent":"w47-finite-shell-worker","Authorization":"Bearer "+os.environ["GH_TOKEN"]}
    request=Request(base,method=method,headers=headers,data=None if data is None else json.dumps(data).encode())
    try:
        with urlopen(request,timeout=35) as response:return response.status,json.load(response)
    except HTTPError as exc:
        return exc.code,None
def fetch(name):
    for shift in range(7):
        try:
            status,obj=call("GET",name)
            if status==200:return b64decode(obj["content"])
            if status==404:return None
            if status not in [429,500,502,503,504]:raise RuntimeError(("read",status,name))
        except (URLError,TimeoutError):pass
        time.sleep(2+shift*2)
    raise TimeoutError(name)
def save(name,raw,msg):
    for shift in range(9):
        old=fetch(name)
        if old is not None:
            if old!=raw:raise ValueError("different immutable item "+name)
            return
        try:
            status,_=call("PUT",name,{"message":msg,"branch":branch,"content":b64encode(raw).decode()})
            if status in [200,201]:return
            if status not in [409,422,429,500,502,503,504]:raise RuntimeError(("write",status,name))
        except (URLError,TimeoutError):pass
        time.sleep(2+shift*2)
    raise TimeoutError(name)
def name(k):return "cross-"+str(k).zfill(3)+".tsv"
output=Path("receipt");output.mkdir(exist_ok=True)
if sys.argv[1]=="build":
    slot,total=map(int,sys.argv[2:4]);assert 0<=slot<total
    binary=str(Path(sys.argv[4]).resolve())
    order=list(range(slot,blocks,total))
    if 0 in order:order=order[1:]+[0]
    for k in order:
        file=output/name(k);previous=fetch(name(k))
        if previous is not None:file.write_bytes(previous)
        else:
            subprocess.run([binary,str(m),str(pairs_path),str(k*size),str(min(size,len(pairs)-k*size)),str(file)],check=True,timeout=7000)
        raw=file.read_bytes();good,fail=verify(k,raw)
        if previous is None:save(name(k),raw,f"A154258: screen and reconstruct {len(good)} remaining fourth-shell inputs in block {k}; {len(fail)} unresolved")
        print(name(k),len(good),len(fail),digest(raw),flush=True)
elif sys.argv[1]=="join":
    files=Path(sys.argv[2]);hashes={};proof_digest=sha256();missing=[];seen=set()
    for k in range(blocks):
        raw=(files/name(k)).read_bytes();good,fail=verify(k,raw)
        hashes[name(k)]=digest(raw);missing.extend(fail)
        for row in good:
            idx,i,j,s,t,p=row
            u=fib[i]+fib[j]**2
            assert u not in seen;seen.add(u)
            proof_digest.update((",".join(map(str,row))+"\n").encode())
    assert len(seen)+len(missing)==len(pairs)
    audit={"root":str(m),"distinct_original_inputs":902023,"all_given_pairs":902973,"original_axis_coverage":881500,
           "new_two_coordinate_coverage":len(seen),"total_exact_arithmetic_coverage":881500+len(seen),"uncovered":missing,
           "reconstructed_equations_sha256":proof_digest.hexdigest(),"input_table_sha256":digest(pairs_raw),"blocks":hashes,
           "primality_status":"GMP probable-prime screening; certificate generation and kernel verification are separate stages","exit":0}
    raw=(json.dumps(audit,indent=2)+"\n").encode();(output/"all-cross-coordinate-equations.json").write_bytes(raw)
    save("all-cross-coordinate-equations.json",raw,"A154258: replay and join the fourth-shell axis and simultaneous-index witness equations")
    print("complete",len(seen),len(missing),flush=True)
else:raise ValueError("mode")
