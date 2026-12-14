"""Read-only MO316208 receipt reconciliation; no claim, candidate search or remote write."""
import base64, collections, datetime as dt, hashlib, json, os, pathlib, subprocess, tempfile, urllib.request
REPO="tharunekam/math-work"
BASE="accf66b5e9dae5e7c320974d7a2a0406d0aef3f1"
START="f17518687fe76be12f8fdac5279572f541abf5ce"
BRANCH="cleanup/mo316208-upper-cap-support-auto-20261205t0350z"
HOST="research/mo316208-cap-host-20261205t1549z"
DIR="cleanup/mo316208-upper-cap-support-998114cb/"
KEY="cleanup:mo316208-upper-cap-support-998114cb"
PARENT="lefttosolve:mo-316208"
LATEST=DIR+"cap-search/successor-20261213-c96-filtered-rank-84/"
TOKEN=os.environ["GH_AUTH_TOKEN"]
def api(p):
    req=urllib.request.Request("https://api.github.com/repos/"+REPO+"/"+p,headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json","User-Agent":"MO316208-read-only-receipt-audit"})
    with urllib.request.urlopen(req,timeout=30) as f:return json.load(f)
def head(b):return api("git/ref/heads/"+b)["object"]["sha"]
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(("blob %d\0"%len(b)).encode()+b).hexdigest()
def read(p,c):
    j=api("contents/"+p+"?ref="+c)
    raw=base64.b64decode(j["content"])
    assert blob(raw)==j["sha"]
    return raw
def live(r):
    e=r.get("expires_at")
    return e is not None and dt.datetime.fromisoformat(e)>dt.datetime.now(dt.UTC)
def guard():
    oh,lh=head("agent-operations"),head("math-fleet-control")
    ops=json.loads(read("research/agent-operations/CONTROL.json",oh))
    fleet=json.loads(read("research/math-fleet/CONTROL.json",lh))
    assert all(not live(v) for k,v in ops["tasks"].items() if "316208" in k)
    rec=ops["tasks"][KEY]
    assert rec["generation"]==84 and rec["expires_at"] is None and rec["checkpoint"]["commit"]==BASE
    assert ops["tasks"][PARENT]["checkpoint"]["commit"]=="a3289b66ed180d4eceab5be226c11a175bdf00ac"
    t=fleet["targets"]["mo-316208"]
    assert not live(t.get("lease") or {}) and not live(fleet["workers"]["w09"].get("lease") or {})
    assert (t.get("publish_intent") or {}).get("state")!="authorized"
    assert head(BRANCH)==BASE and head(HOST)==os.environ["GITHUB_SHA"]
    assert head("research/math-fleet/w09")=="29e09a853d2525b3fd034023e294cbe5d5860701"
    assert api("git/matching-refs/heads/research/agent-claims-host-w09-")==[]
    refs=api("git/matching-refs/heads/research/mo316208-cap-host-")
    assert [r["ref"] for r in refs]==["refs/heads/"+HOST]
    for b in [HOST,"research/mo316208-cap-host-20261205t1419z","research/agent-claims-host-w09-20261205t1108z"]:
        import urllib.parse
        runs=api("actions/runs?branch="+urllib.parse.quote(b,safe="")+"&per_page=100")["workflow_runs"]
        assert all(r["status"]=="completed" or str(r["id"])==os.environ["GITHUB_RUN_ID"] for r in runs)
    print("AUDIT_GUARD="+json.dumps(dict(ops_revision=ops["revision"],fleet_revision=fleet["revision"],ops_head=oh,fleet_head=lh,checkpoint=BASE)),flush=True)
def objects(v):
    if isinstance(v,dict):
        yield v
        for w in v.values():yield from objects(w)
    elif isinstance(v,list):
        for w in v:yield from objects(w)
guard()
with tempfile.TemporaryDirectory() as td:
    env={k:v for k,v in os.environ.items() if k not in ("GH_AUTH_TOKEN","GITHUB_TOKEN") and not k.startswith("GIT_CONFIG_")}
    env.update(GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+TOKEN).encode()).decode(),GIT_TERMINAL_PROMPT="0")
    def git(*a):return subprocess.run(["git",*a],cwd=td,env=env,check=True,capture_output=True).stdout
    git("init","-q")
    git("remote","add","origin","https://github.com/"+REPO+".git")
    git("fetch","--no-tags","--depth=512","origin","refs/heads/"+BRANCH)
    assert git("rev-parse","FETCH_HEAD").decode().strip()==BASE
    git("merge-base","--is-ancestor",START,BASE)
    history=git("log","--reverse","--format=%H %s","--name-status",START+".."+BASE)
    print("HISTORY_SHA256="+sha(history),flush=True)
    tree={}
    for row in git("ls-tree","-r","-z",BASE,DIR).split(b"\0"):
        if row:
            meta,p=row.split(b"\t",1);mode,typ,h=meta.decode().split()
            assert typ=="blob"
            tree[p.decode()]=h
    def bytes_at(p):
        raw=git("cat-file","blob",tree[p])
        assert blob(raw)==tree[p]
        return raw
    prior_rows=json.loads(bytes_at(LATEST+"receipt-reconciliation.json"))["rows"]
    assert len(prior_rows)==276
    prior={r["path"]:r["sha256"] for r in prior_rows}
    assert len(prior)==276 and all(tree[r["path"]]==r["blob"] for r in prior_rows)
    geometry=[]
    unresolved=[]
    rows=[]
    for p in sorted(tree):
        name=pathlib.PurePosixPath(p).name
        if not (name.endswith(".receipt.json") or name in ("results.json","large-row-attempts.json")):continue
        raw=bytes_at(p); v=json.loads(raw); h=sha(raw)
        if p in prior:assert prior[p]==h,(p,"prior hash mismatch")
        rs=list(objects(v))
        assert all(not r.get("exact_upper_verified",False) and not r.get("cap_full_replay",False) for r in rs)
        states=collections.Counter(str(r["status"]) for r in rs if "status" in r)
        solvers=sorted({str(r["solver"]) for r in rs if "solver" in r})
        rows.append(dict(path=p,blob=tree[p],sha256=h,bytes=len(raw),prior_match=p in prior,statuses=dict(states),solvers=solvers))
        found=[]
        for q in rs:
            if not isinstance(q.get("C"),int):continue
            fields={k:q[k] for k in ("C","shift","sink","core_id","core","mask","status","solver","source_sha256","model_sha256","graph_sha256","catalogue_sha256","retained_arcs","fallback_poles","seconds","packet_sha256") if k in q and isinstance(q[k],(str,int,float,type(None)))}
            found.append(fields)
        if found:geometry.append(dict(path=p,blob=tree[p],records=found))
        else:unresolved.append(dict(path=p,blob=tree[p],statuses=dict(states),packet_hashes=sorted({str(q["packet_sha256"]) for q in rs if "packet_sha256" in q})))
    assert len(rows)==278,len(rows)
    assert sum(r["prior_match"] for r in rows)==276
    result=json.loads(bytes_at(LATEST+"results.json"))
    receipt=json.loads(bytes_at(LATEST+"unfixed-C96-core5-filtered-rank.receipt.json"))
    assert result==[receipt] or result==receipt
    assert receipt["status"]=="BUDGET"
    for p,h in json.loads(bytes_at(LATEST+"MANIFEST.json")).items():
        assert sha(bytes_at(p))==h,p
    state=json.loads(bytes_at(DIR+"STATE.json"))
    assert state["canonical_statement_blob"]=="ccbeb62b02bc08dac572c0ae55fe2260a2d369db" and not state["upper_cap_found"]
    assert state["successor_branch"]==BRANCH
    # Read the actual textual prerequisites from all required directories.
    review=[]
    for p in sorted(tree):
        rel=p.removeprefix(DIR)
        if rel.startswith(("allowed-upper/","cap-review/","triage-upper/","cap-search/","cap-prefix-review/")) and (p.endswith((".md",".py",".cpp",".lean",".json",".jsonl",".txt"))):
            raw=bytes_at(p)
            review.append((p,sha(raw)))
    guard()
    for r in geometry:print("GEOMETRY_RECORD="+json.dumps(r,sort_keys=True),flush=True)
    for r in unresolved:print("GEOMETRY_UNRESOLVED="+json.dumps(r,sort_keys=True),flush=True)
    counts=collections.Counter()
    incomplete=collections.Counter()
    for r in geometry:
        for q in r["records"]:
            keys=("C","shift","sink","core_id","mask")
            if all(k in q for k in keys):counts[tuple(q[k] for k in keys)]+=1
            else:incomplete[q["C"]]+=1
    print("GEOMETRY_CENSUS="+json.dumps(dict(complete=[dict(zip(("C","shift","sink","core_id","mask","receipt_records"),(*k,v))) for k,v in sorted(counts.items(),key=lambda z:str(z[0]))],incomplete_widths=dict(incomplete),unresolved_receipts=len(unresolved),geometry_manifest_sha256=sha(json.dumps(geometry,sort_keys=True).encode()),unresolved_manifest_sha256=sha(json.dumps(unresolved,sort_keys=True).encode()),note="Receipt records include duplicate summaries. Missing geometry is not evidence of an untested geometry. No candidate computation."),sort_keys=True),flush=True)
    for r in rows:print("RECEIPT_AUDIT="+json.dumps(r,sort_keys=True),flush=True)
    print("AUDIT_COMPLETE="+json.dumps(dict(checkpoint=BASE,actual_receipts=len(rows),prior_hash_matches=276,latest_receipts_equal=True,review_files=len(review),receipt_manifest_sha256=sha(json.dumps(rows,sort_keys=True).encode()),review_manifest_sha256=sha(json.dumps(review,sort_keys=True).encode()),history_sha256=sha(history),candidate_search=False,claim=False,remote_write=False),sort_keys=True),flush=True)
