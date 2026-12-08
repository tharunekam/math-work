"""Verify the entire H2 shell around the 40-digit Proth root using 650 independent certificates."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import os
import sys

HERE=Path(__file__).resolve().parent
OUT=Path("receipt")
spec=spec_from_file_location("curves", HERE/"certify-competing-residuals.py")
curves=module_from_spec(spec)
spec.loader.exec_module(curves)

def certify_blocks(data):
    OUT.mkdir(exist_ok=True)
    for start in range(0,len(data["groups"]),50):
        rows=[]
        for idx,g in enumerate(data["groups"][start:start+50],start):
            p=int(g["p"])
            rows.append({"index":idx,"D":g["D"],"cert":curves.certify(p,OUT/f"pari-shell-{idx:03}.txt")})
        dest=OUT/f"shell-B16-block-{start//50:02}.json"
        dest.write_text(json.dumps(rows,separators=(",",":"))+"\n")
        print(f"Certified {len(rows)} distinct residuals in {dest.name}",flush=True)
        if os.environ.get("GH_TOKEN"):
            persist(dest)

def persist(path, folder="whole-shell-B16"):
    if folder not in ("whole-shell-B16", "whole-shell-B32", "whole-shell-B64-native", "whole-shell-B128-native"):
        raise ValueError("unknown shell")
    from base64 import b64encode
    from hashlib import sha1
    from urllib.error import HTTPError
    from urllib.parse import quote
    from urllib.request import Request,urlopen
    from time import sleep
    branch="research/math-fleet/w47"
    base="https://api.github.com/repos/tharunekam/math-work/contents/research/math-fleet/workers/w47/runs/a154258/analysis/prime-square-sieve/sparse-displacement-20261208/"+folder+"/"
    headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}
    url=base+path.name;buf=path.read_bytes()
    blob=sha1(b"blob "+str(len(buf)).encode()+b"\0"+buf).hexdigest()
    for i in range(9):
        try:
            with urlopen(Request(url+"?ref="+quote(branch,safe=""),headers=headers),timeout=60) as res:
                existing=json.load(res)
            if existing["sha"]!=blob:
                print("Preserve the earlier canonical certificate for",path.name,flush=True)
            return
        except HTTPError as ex:
            if ex.code!=404:raise
        payload={"message":f"A154258: persist verified whole-shell proof {path.name} (0 sorry)","content":b64encode(buf).decode(),"branch":branch}
        try:
            with urlopen(Request(url,method="PUT",headers=headers,data=json.dumps(payload).encode()),timeout=90) as res:result=json.load(res)
            assert result["content"]["sha"]==blob
            print("Durable", result["commit"]["sha"],path.name,flush=True)
            return
        except HTTPError as ex:
            if ex.code not in (409,422,502,503,504) or i==8: raise
            sleep(2+i)

def replay(data,directory):
    root=data["root"];m=int(root["m"]);k=int(root["k"]);power=2**root["a"]
    assert k*power+1==m and 0<k<power and k%2 and pow(root["w"],(m-1)//2,m)==m-1
    ds=[int(g["D"]) for g in data["groups"]]
    dimensions = {16: (650, 16349), 32: (1433, 55279)}
    expected_groups, expected_domain = dimensions[root["B"]]
    assert len(ds)==len(set(ds))==expected_groups and all(D%2==0 and D!=0 for D in ds)
    hashes=[];checked=set();links=0
    for path in sorted(directory.glob(f"shell-B{root['B']}-block-*.json")):
        buf=path.read_bytes(); hashes.append([path.name,sha256(buf).hexdigest()])
        for row in json.loads(buf):
            idx=row["index"];cert=row["cert"];D=ds[idx];p=m*m-D
            assert idx not in checked and row["D"]==str(D) and str(p)==data["groups"][idx]["p"]==cert["prime"]
            assert p>=3 and p%2 and p!=m*m
            expected=p
            for rec in cert["links"]:
                n,q,a,b,x,y=(int(rec[z]) for z in ("n","q","a","b","x","y"))
                assert expected==n
                curves.link(n,q,a,b,x,y)
                expected=q;links+=1
            assert str(expected)==cert["leaf"]
            curves.verify_lucas(expected,cert["lucas"]);checked.add(idx)
    assert checked==set(range(len(ds)))
    hi=2*m+max(ds);f=[0,1]
    while f[-1]<=hi: f.append(f[-1]+f[-2])
    pool={}
    for j in range(2,len(f)):
        sq=f[j]**2
        if 1+sq>hi:break
        for i in range(2,len(f)):
            u=f[i]+sq
            if u>hi:break
            if f[i]%2 or f[j]%2:pool.setdefault(u,(i,j))
    domain={u:ij for u,ij in pool.items() if u<=2*m}
    remain=set(domain);witness={}
    for idx,D in enumerate(ds):
        count=0
        for u in list(remain):
            alt=pool.get(u+D)
            if alt is None:continue
            i,j=domain[u];s,t=alt;p=m*m-D;n=m*m+u
            assert min(i,j,s,t)>=2 and n>450 and m*m<n<(m+1)**2
            assert f[i]+f[j]**2==u and (f[i]%2 or f[j]%2)
            assert p+f[s]+f[t]**2==n and (f[s]%2 or f[t]%2)
            witness[u]=(i,j,s,t,idx);remain.remove(u);count+=1
        assert count==data["groups"][idx]["count"]
    assert not remain and len(domain)==len(witness)==expected_domain
    h=sha256()
    for u in sorted(witness):h.update((",".join(map(str,(u,*witness[u])))+"\n").encode())
    return {"root":str(m),"given_offsets_inclusive":[2,str(2*m)],"entire_eligible_domain":len(domain),
            "closed":len(witness),"distinct_certified_competing_primes":len(checked),
            "elliptic_links_independently_replayed":links,"witness_table_sha256":h.hexdigest(),
            "certificate_blocks":hashes,"git_commit":os.environ.get("SOURCE_PIN"),
            "run":os.environ.get("GITHUB_RUN_ID"),"status":"verified H2 for every eligible input above this single prime square"}

if __name__=="__main__":
    data=json.loads((HERE/"complete-prime-square-B16-candidates.json").read_text())
    directory=Path(sys.argv[2]) if len(sys.argv)>2 else OUT
    if sys.argv[1]=="produce":certify_blocks(data)
    elif sys.argv[1]!="replay":raise ValueError("expected produce or replay")
    r=replay(data,directory)
    OUT.mkdir(exist_ok=True)
    output=OUT/"whole-shell-B16-receipt.json"
    output.write_text(json.dumps(r,indent=2)+"\n");print(json.dumps(r),flush=True)
    if os.environ.get("GH_TOKEN"):persist(output)
