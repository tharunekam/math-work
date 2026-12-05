"""Read every changed filename on related public PRs and calibrate the canonical history reader with a known merge."""
import gzip,json,subprocess,time
from datetime import datetime,timezone
from pathlib import Path
from direct_state import gql
OUT=Path("result");OUT.mkdir(exist_ok=True)
T="Erdos687.erdos_687.parts.iii";A="Erdos687.erdos_687"
SEED="02beceeb90147e12e86a7fec45d62dbd71e6cfa7"
CONTROL="proofs/Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R3.H3.R3.H1.lean"
def serialize(path,data):path.write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))
def now():return datetime.now(timezone.utc).isoformat()
def direct(p):
    short=p.rsplit("/",1)[-1].removesuffix(".lean")
    return short in {T,A} or (short.rsplit(".R",1)[0] in {T,A} and short.rsplit(".R",1)[-1].isdigit())
query='query($oid:GitObjectID!,$p:String!){repository(owner:"lefttosolve2",name:"open-math-agents"){object(oid:$oid){... on Commit{oid history(first:5,path:$p,since:"2026-12-03T00:00:00Z"){nodes{oid committedDate messageHeadline}}}}}}'
control=gql(query,oid=SEED,p=CONTROL)["object"]
actual=json.loads(subprocess.check_output(["gh","api","repos/lefttosolve2/open-math-agents/commits/"+SEED],timeout=60))
assert actual["sha"]==SEED and any(f["filename"]==CONTROL and f["status"]=="added" for f in actual["files"])
known_history=[v["oid"] for v in control["history"]["nodes"]]
print("KNOWN HISTORY CONTROL",SEED,CONTROL,known_history,flush=True)
state={"seed":15943864444,"checked":now(),"known_control":{"merge":SEED,"path":CONTROL,"direct_added":True,"history":known_history},
       "rows":{},"complete":False}
src=json.loads(gzip.decompress(Path("seed/state.json.gz").read_bytes()))
terms=("erdos687","erdős 687","erdos 687","erdős687","jacobsthal")
numbers=sorted(int(n) for n,v in src["records"]["lefttosolve2"].items() if v[0] in {"OPEN","MERGED"} and any(t in v[2].lower() for t in terms))
for offset in range(0,len(numbers),4):
    ids=numbers[offset:offset+4]
    try:
        fields=" ".join("p"+str(n)+":pullRequest(number:"+str(n)+"){number state headRefOid files(first:10){totalCount nodes{path} pageInfo{hasNextPage endCursor}}}" for n in ids)
        response=gql('query{repository(owner:"lefttosolve2",name:"open-math-agents"){'+fields+'}}')
        for n in ids:
            pr=response["p"+str(n)]
            if pr["number"]!=n:raise ValueError("different PR identity")
            data=pr.pop("files");names=[r["path"] for r in data["nodes"]]
            while data["pageInfo"]["hasNextPage"]:
                q='query($c:String!){repository(owner:"lefttosolve2",name:"open-math-agents"){pullRequest(number:'+str(n)+'){headRefOid files(first:10,after:$c){totalCount nodes{path}pageInfo{hasNextPage endCursor}}}}}'
                more=gql(q,c=data["pageInfo"]["endCursor"])["pullRequest"]
                if more["headRefOid"]!=pr["headRefOid"]:raise ValueError("PR advanced during file pagination")
                data=more["files"];names.extend(r["path"] for r in data["nodes"])
            if len(set(names))!=data["totalCount"] or len(names)!=len(set(names)):raise ValueError("incomplete actual changed file list")
            pr["paths"]=names;pr["direct_paths"]=[p for p in names if direct(p)]
            state["rows"][str(n)]=pr
            if pr["direct_paths"]:print("RELEVANT",n,pr["state"],pr["direct_paths"],flush=True)
        serialize(OUT/"related.json.gz",state)
    except (RuntimeError,subprocess.TimeoutExpired) as exc:
        print("GraphQL batch deferred to individual public file lists",ids,str(exc)[:180],flush=True)
        for n in ids:
            if str(n) in state["rows"]:continue
            try:
                repo="repos/lefttosolve2/open-math-agents/pulls/"+str(n)
                def api(route,params):
                    out=subprocess.run(["gh","api",route,"--jq",params],capture_output=True,timeout=65)
                    if out.returncode:raise RuntimeError(out.stderr.decode(errors="replace")[:250])
                    return json.loads(out.stdout)
                details=api(repo,"{number,state,merged_at,headRefOid:.head.sha,changed_files}")
                names=[]
                for pg in range(1,31):
                    rows=api(repo+"/files?per_page=100&page="+str(pg),"map(.filename)")
                    names.extend(rows)
                    if len(rows)<100:break
                if len(set(names))!=len(names) or len(names)!=details["changed_files"]:raise ValueError("unbounded or truncated file list")
                pr={"number":n,"state":"MERGED" if details["merged_at"] else details["state"].upper(),"headRefOid":details["headRefOid"],
                    "paths":names,"direct_paths":[p for p in names if direct(p)],"source":"REST fallback"}
                state["rows"][str(n)]=pr
                if pr["direct_paths"]:print("RELEVANT",n,pr["state"],pr["direct_paths"],flush=True)
            except (RuntimeError,subprocess.TimeoutExpired,ValueError) as individual:
                state.setdefault("unresolved",{})[str(n)]=str(individual)[:280]
                print("UNRESOLVED",n,str(individual)[:180],flush=True)
            serialize(OUT/"related.json.gz",state)
    time.sleep(1)
state["complete"]=len(state["rows"])==len(numbers);state["finished"]=now()
serialize(OUT/"related.json.gz",state)
print("RELATED RESULTS",len(numbers),len(state["rows"]),state["complete"],"positive history",SEED in known_history,state.get("diagnostic"),flush=True)
