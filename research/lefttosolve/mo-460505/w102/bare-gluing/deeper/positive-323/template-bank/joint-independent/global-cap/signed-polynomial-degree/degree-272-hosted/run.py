"""Complete frozen specimen-323 three-host polynomial profiles, with immutable per-range receipts."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

REPO="tharunekam/math-work"
BRANCH="research/math-fleet/w102"
ROOT="research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/signed-polynomial-degree"
GEOMETRY=[6318,406211,18856529,196948469]
def sha(b): return hashlib.sha256(b).hexdigest()
def compact(obj): return (json.dumps(obj,separators=(",",":"),sort_keys=True)+"\n").encode()
def api(path,method="GET",data=None):
    headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"User-Agent":"W102-degree272","Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"}
    if data is not None:headers["Content-Type"]="application/json"
    req=Request("https://api.github.com/repos/"+REPO+"/contents/"+quote(path,safe="/"),headers=headers,data=data,method=method)
    return req
def existing(path):
    req=api(path);req.full_url+="?ref="+quote(BRANCH,safe="")
    for attempt in range(5):
        try:
            with urlopen(req,timeout=30) as r:
                return base64.b64decode(json.load(r)["content"])
        except HTTPError as e:
            if e.code==404:return None
            if e.code not in (429,500,502,503,504) or attempt==4:raise
        except (URLError,TimeoutError):
            if attempt==4:raise
        time.sleep(2**attempt)
def reserve_free_put(path,body,lo,hi):
    message=f"MO-460505 W102 verify the degree-272 three-host polynomial range {lo}–{hi} (0 sorry)"
    payload=compact({"branch":BRANCH,"message":message,"content":base64.b64encode(body).decode()})
    for attempt in range(8):
        current=existing(path)
        if current is not None:
            if current!=body:raise RuntimeError("conflicting immutable receipt: "+path)
            return
        try:
            with urlopen(api(path,"PUT",payload),timeout=40) as response:
                if response.status!=201:raise RuntimeError(f"unexpected creation status {response.status}")
        except HTTPError as e:
            if e.code not in (409,422,429,500,502,503,504):raise
        except (TimeoutError,URLError):pass
        check=existing(path)
        if check is not None:
            if check!=body:raise RuntimeError("readback mismatch: "+path)
            return
        time.sleep(min(15,1+2**attempt))
    raise RuntimeError("immutable write was not acknowledged")
def public_blob(meta):
    url="https://raw.githubusercontent.com/"+REPO+"/"+meta["ref"]+"/"+quote(meta["path"],safe="/")
    for attempt in range(5):
        try:
            with urlopen(url,timeout=90) as r: data=r.read()
            if sha(data)!=meta["sha256"]:raise RuntimeError("wrong scientific input: "+meta["filename"])
            return data
        except (URLError,TimeoutError):
            if attempt==4:raise
            time.sleep(2**attempt)
def verify(lines,expected,stderr):
    if len(lines)!=len(expected):raise ValueError("missing presentation")
    residual={}
    for line in stderr.splitlines():
        flag,p,a,b,c=line.split()
        if flag!="unresolved":raise ValueError("unrecognized candidate diagnostic")
        residual.setdefault(int(p),[]).append([int(a),int(b),int(c)])
    for line,p in zip(lines,expected):
        cols=line.split()
        if len(cols)<6 or int(cols[0])!=p or int(cols[1])!=78778593:raise ValueError("wrong field or unsigned geometry")
        cats=[tuple(map(int,c.split(","))) for c in cols[2:6]]
        if any(len(c)!=3 or not 0<=c[2]<=c[1]<=c[0] for c in cats):raise ValueError("invalid count")
        if [a for a,b,c in cats]!=GEOMETRY or cats[0][1]!=GEOMETRY[0]:raise ValueError("geometry data mismatch")
        if sum(a for a,b,c in cats)+int(cols[1])!=294996120:raise ValueError("incomplete native coverage")
        hist=[tuple(map(int,x.split(":"))) for x in cols[6:]]
        if len(set(x for x,n in hist))!=len(hist) or any(not(0<x<2187 and n>0) for x,n in hist):raise ValueError("bad signed trace")
        if sum(n for x,n in hist)!=sum(b-c for a,b,c in cats):raise ValueError("violation count mismatch")
        if sum(c for a,b,c in cats)!=len(residual.get(p,())):raise ValueError("lost survivor IDs")
    if not set(residual)<=set(expected):raise ValueError("unexpected terminal field")
    return residual
def main():
    if len(sys.argv)==2 and sys.argv[1]=="--self-test":
        assert verify(["11 78778593 6318,6318,0 406211,202,0 18856529,4,0 196948469,0,0 12:6520 13:4"],[11],"")=={}
        try:verify(["11 78778593 6318,6318,0 406211,202,0 18856529,4,0 196948469,0,0 12:6520"],[11],"")
        except ValueError:pass
        else:raise RuntimeError("negative control failed")
        print("validated observed field, negative control and kernel protocol");return
    if os.environ.get("GITHUB_REPOSITORY")!=REPO or os.environ.get("GITHUB_REF")!="refs/heads/"+BRANCH:
        raise RuntimeError("this finite calculation is exclusive to W102")
    manifest_file,lane_s,digest=sys.argv[1:];lane=int(lane_s);data=Path(manifest_file).read_bytes()
    if sha(data)!=digest:raise RuntimeError("manifest SHA mismatch")
    m=json.loads(data);ps=m["moduli"]
    if not (m["version"]==1 and m["specimen"]==323 and len(ps)==269 and ps==sorted(set(ps)) and ps[0]>m["last_closed_modulus"]==308 and m["chunk_size"]==6 and m["lanes"]==6 and 0<=lane<6):raise ValueError("invalid task partition")
    batches=[ps[i:i+6] for i in range(0,len(ps),6)]
    def name(ns):return ROOT+"/degree-272-hosted/power/"+f"{ns[0]:04d}-{ns[-1]:04d}.json"
    todo=[]
    for i,ns in enumerate(batches):
        if i%6!=lane:continue
        old=existing(name(ns))
        if old is None:todo.append(ns);continue
        j=json.loads(old)
        if j["manifest_sha256"]!=digest or j["moduli"]!=ns:raise RuntimeError("existing range has a foreign identity")
        verify(j["profiles"],ns,j["unresolved_witness_lines"])
    if not todo:
        print("Every assigned field has an immutable verified range.");return
    with tempfile.TemporaryDirectory() as temp:
        wd=Path(temp)
        for file in m["source_files"]:(wd/file["filename"]).write_bytes(public_blob(file))
        for support in [19,29,21]:
            subprocess.run([sys.executable,"decode-native-59984.py","native-59984-physical.json",f"s{support}.tsv","--tsv-support",str(support)],cwd=wd,check=True,timeout=120)
        subprocess.run(["c++","-std=c++17","-O3","-Wno-return-type","verify-three-host-degree-272.cpp","-o","census"],cwd=wd,check=True,timeout=180)
        for ns in todo:
            run=subprocess.run(["./census","s19.tsv","s29.tsv","s21.tsv",str(ns[0]),str(ns[-1])],cwd=wd,check=True,capture_output=True,text=True,timeout=640)
            lines=run.stdout.splitlines();remaining=verify(lines,ns,run.stderr)
            record={"specimen":323,"scope":"Every signed native triple for each listed field, among the frozen 515/696/823 rows; retained interpolants are only necessary-condition candidates.","manifest_sha256":digest,"moduli":ns,"profiles":lines,"unresolved_witness_lines":run.stderr,"remaining_interpolants":sum(map(len,remaining.values()))}
            reserve_free_put(name(ns),compact(record),ns[0],ns[-1])
            print("checkpoint",ns[0],ns[-1],"presentations",len(ns),"unresolved",record["remaining_interpolants"],flush=True)
if __name__=="__main__":main()
