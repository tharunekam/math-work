"""Resume the pinned global PR census and read complete changed-file lists by immutable head."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from io import BytesIO
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from zipfile import ZipFile
from urllib.parse import urlencode

OUT=Path("results")
OUT.mkdir(exist_ok=True)
OWNER="lefttosolve2"
REPO="open-math-agents"
ORIGINAL=16003509521
ORIGINAL_HASH="b08d150c0c1901ad8583dd37c4ff4cc8eb1afd30ea47a0419959da91fda96c8f"
STEP="Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
MASS=STEP+".R1.H1"
TARGETS=["proofs/"+STEP+".lean","reductions/"+STEP+".R2.lean","proofs/"+MASS+".lean","reductions/"+MASS+".R1.lean"]
TARGETS += [f"proofs/{STEP}.R2.H{n}.lean" for n in range(1,5)]
FIELDS="number state headRefOid baseRefName updatedAt mergedAt"


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00","Z")


def dump(path, data):
    raw=(json.dumps(data,separators=(",",":"),sort_keys=True)+"\n").encode()
    path.write_bytes(gzip.compress(raw,mtime=0))
    return sha256(raw).hexdigest()


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def gh(args):
    for attempt in range(4):
        p=subprocess.run(["gh","api",*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
        if p.returncode==0: return p.stdout
        message=p.stderr.decode(errors="replace")
        if "rate limit" in message.lower():
            quota=subprocess.run(["gh","api","rate_limit"],capture_output=True,timeout=40)
            if quota.returncode==0:
                limits=json.loads(quota.stdout)["resources"]
                item=limits["graphql" if args[0]=="graphql" else "core"]
                if item["remaining"]==0 and attempt<3:
                    reset=datetime.fromtimestamp(item["reset"],timezone.utc)
                    print("Provider quota reset:",reset.isoformat(),flush=True)
                    time.sleep(max(1,(reset-datetime.now(timezone.utc)).total_seconds()+2)); continue
            raise RuntimeError(message[:350])
        if attempt==3: raise RuntimeError(message[:350])
        time.sleep(2**attempt)
    raise RuntimeError("unreachable")


def gql(body):
    query="query { rateLimit { cost remaining resetAt } repository(owner:\"lefttosolve2\",name:\"open-math-agents\") { "+body+" } }"
    obj=json.loads(gh(["graphql","-f","query="+query]))
    if obj.get("errors"): raise RuntimeError(str(obj["errors"])[:450])
    rate=obj["data"]["rateLimit"]
    if rate["remaining"]<max(12,rate["cost"]*2):
        reset=datetime.fromisoformat(rate["resetAt"].replace("Z","+00:00"))
        wait=max(1,(reset-datetime.now(timezone.utc)).total_seconds()+2)
        print("Recorded provider quota; resuming at",rate["resetAt"],flush=True)
        time.sleep(wait)
    return obj["data"]["repository"]


def source_population():
    prefix=f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{ORIGINAL}"
    meta=json.loads(gh([prefix]))
    assert meta["workflow_run"]["id"]==47662102278 and meta["digest"]=="sha256:"+ORIGINAL_HASH
    raw=gh([prefix+"/zip"])
    assert len(raw)==3853312 and sha256(raw).hexdigest()==ORIGINAL_HASH
    with ZipFile(BytesIO(raw)) as z:
        assert z.testzip() is None
        original=json.loads(gzip.decompress(z.read("lefttosolve2-census.json.gz")))
    assert original["observed_open"]==51499 and original["provider_open"]==51500
    assert original["pages"] and len(original["records"])>=68897
    return original


def delta(rows, since):
    cursor=None
    while True:
        arg=("after:"+json.dumps(cursor)+",") if cursor else ""
        page=gql("pullRequests("+arg+"first:100,orderBy:{field:UPDATED_AT,direction:DESC}){nodes{"+FIELDS+"} pageInfo{hasNextPage endCursor}}")["pullRequests"]
        stop=False
        for row in page["nodes"]:
            if row["updatedAt"]<since:
                stop=True
            else:
                rows[str(row["number"])]=row
        info=page["pageInfo"]
        if stop or not info["hasNextPage"]: break
        assert info["endCursor"] and info["endCursor"]!=cursor
        cursor=info["endCursor"]


def canonical_history(head, path):
    """Query the last change reachable from the exact canonical commit."""
    try:
        endpoint = f"repos/{OWNER}/{REPO}/commits?" + urlencode({"sha":head,"per_page":1,"path":path})
        rows = json.loads(gh([endpoint]))
        return [row["sha"] for row in rows], "commit-list"
    except (RuntimeError, subprocess.TimeoutExpired) as rest_error:
        if "rate limit" in str(rest_error).lower():
            raise
        selector = ("object(oid:" + json.dumps(head) + "){... on Commit {oid history(first:1,path:"
                    + json.dumps(path) + "){nodes{oid}}}}")
        try:
            commit = gql(selector)["object"]
            if not commit or commit["oid"] != head:
                raise ValueError("Canonical commit identity differs")
            return [row["oid"] for row in commit["history"]["nodes"]], "commit-history"
        except (RuntimeError, subprocess.TimeoutExpired) as graph_error:
            if "rate limit" in str(graph_error).lower():
                raise
            return None, "Both history queries failed: " + str(rest_error)[:120] + " / " + str(graph_error)[:120]


def physical_history_required(source):
    # Unknown history requires a direct path check on every relevant head.
    return any(value is None or value for value in source["canonical_main_history"].values())


def inventory():
    original=source_population()
    rows=original["records"]
    since=original["started"]
    census=None
    for _ in range(6):
        start=now()
        delta(rows,since)
        actual=gql("pullRequests(states:OPEN){totalCount}")["pullRequests"]["totalCount"]
        observed=sum(v["state"]=="OPEN" for v in rows.values())
        print("INVENTORY_DELTA",start,actual,observed,flush=True)
        if actual==observed:
            census={"start":start,"observed":now(),"provider_open":actual,"observed_open":observed}
            break
        since=start
        time.sleep(2)
    if census is None:
        # A page may have lost an older, otherwise untouched row. Recover it by a smaller
        # open-only census; keep the original recent-merge records and do not infer closures.
        began=now(); seen=set(); cursor=None
        while True:
            arg=("after:"+json.dumps(cursor)+",") if cursor else ""
            page=gql("pullRequests("+arg+"first:100,states:OPEN,orderBy:{field:CREATED_AT,direction:ASC}){nodes{"+FIELDS+"} pageInfo{hasNextPage endCursor}}")["pullRequests"]
            for value in page["nodes"]:
                key=str(value["number"]);seen.add(key);rows[key]=value
            info=page["pageInfo"]
            if not info["hasNextPage"]: break
            assert info["endCursor"] and info["endCursor"]!=cursor
            cursor=info["endCursor"]
        missing=[int(k) for k,v in rows.items() if v["state"]=="OPEN" and k not in seen]
        for off in range(0,len(missing),40):
            chunk=missing[off:off+40]; obj=gql(" ".join("p%d:pullRequest(number:%d){%s}"%(n,n,FIELDS) for n in chunk))
            for n in chunk:
                value=obj["p"+str(n)]
                if value is None: raise ValueError("Old PR metadata unavailable: "+str(n))
                rows[str(n)]=value
        for _ in range(5):
            start=now();delta(rows,began);actual=gql("pullRequests(states:OPEN){totalCount}")["pullRequests"]["totalCount"]
            observed=sum(v["state"]=="OPEN" for v in rows.values())
            if actual==observed:
                census={"start":start,"observed":now(),"provider_open":actual,"observed_open":observed};break
            began=start
        if census is None:
            dump(OUT/"unfinished-population.json.gz",rows)
            raise ValueError("Provider population still differs after the second complete snapshot")
    cutoff=(datetime.now(timezone.utc)-timedelta(days=3)).isoformat(timespec="seconds").replace("+00:00","Z")
    rows={k:v for k,v in rows.items() if v["state"]=="OPEN" or v.get("mergedAt") and v["mergedAt"]>=cutoff}
    head=json.loads(gh(["repos/"+OWNER+"/"+REPO+"/git/ref/heads/main"]))["object"]["sha"]
    census.update({"rows":rows,"cutoff":cutoff,"base":head,"original_zip_sha256":ORIGINAL_HASH})
    # Preserve the authenticated complete population before querying independent path history.
    dump(OUT/"population-before-history.json.gz",census)
    history={path:canonical_history(head,path) for path in TARGETS}
    controls={path:result[0] for path,result in history.items()}
    census["canonical_main_history"]=controls
    census["canonical_history_source"]={path:result[1] for path,result in history.items()}
    dump(OUT/"population.json.gz",census)
    print("STABLE_POPULATION",census["observed"],len(rows),actual,census["base"],json.dumps(controls),flush=True)


def data(p, fields, after=None):
    arg="first:50"+(",after:"+json.dumps(after) if after else "")
    return "p"+str(p)+":pullRequest(number:"+str(p)+"){"+fields+" files("+arg+"){totalCount nodes{path} pageInfo{hasNextPage endCursor}}}"


def fallback_files(number, expected, reason):
    """Use REST's changed-files field, with both endpoint reads pinned to the same head."""
    prefix = f"repos/{OWNER}/{REPO}/pulls/{number}"
    head = expected["headRefOid"]
    meta = json.loads(gh([prefix]))
    if meta["head"]["sha"] != head:
        raise ValueError(f"PR {number} moved before the REST read")
    total = meta["changed_files"]
    paths = []
    for page in range(1, (min(total, 3000) + 99)//100 + 1):
        chunk = json.loads(gh([prefix+f"/files?per_page=100&page={page}"]))
        if not isinstance(chunk,list) or any(not isinstance(r.get("filename"),str) for r in chunk):
            raise ValueError(f"malformed changed-files response for PR {number}")
        paths.extend(row["filename"] for row in chunk)
    after = json.loads(gh([prefix]))
    if (after["head"]["sha"] != head or after["base"]["sha"] != meta["base"]["sha"]
            or after["changed_files"] != total):
        raise ValueError(f"PR {number} moved during the REST read")
    expected["paths"] = paths
    expected["full_changed_file_list"] = len(paths) == len(set(paths)) == total
    expected["changed_file_count"] = total
    expected["path_source"] = "REST fallback after "+reason
    return expected


def restore_originals():
    """Use the completed original population and every recoverable row of the original shard."""
    specs=[
        (16022350253,7110939,"26e321aab24fe9932c9d08744b7b08a251c1cecd6f62a82e0922df18846e0a62",
         "population.json.gz", Path("input/population.json.gz")),
        (16024382338,3333,"0a53e6e635a43c00e1625dff0cda3bf68742eac70c1bd6c19b89a1a6a32976f7",
         "shard-3-rows.json.gz", Path("input/original-shard.json.gz")),
    ]
    for aid,size,digest,member,path in specs:
        api=f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{aid}"
        meta=json.loads(gh([api]))
        if (meta["workflow_run"]["id"] != 47710950287 or meta["digest"] != "sha256:"+digest
                or meta["size_in_bytes"] != size):
            raise ValueError(f"original artifact identity changed: {aid}")
        raw=gh([api+"/zip"])
        if len(raw)!=size or sha256(raw).hexdigest()!=digest:
            raise ValueError(f"original ZIP digest changed: {aid}")
        with ZipFile(BytesIO(raw)) as archive:
            if archive.testzip() is not None: raise ValueError("original ZIP CRC error")
            data=archive.read(member)
            json.loads(gzip.decompress(data))
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_bytes(data)
        print("RESTORED_ORIGINAL",aid,digest,member,len(data),flush=True)


def group(numbers):
    try:
        response=gql(" ".join(data(p,FIELDS) for p in numbers))
    except (RuntimeError,subprocess.TimeoutExpired) as exc:
        if len(numbers)==1:
            raise
        # File resolver timeouts are query-size sensitive. Keep successful halves.
        if "rate limit" in str(exc).lower(): raise
        mid=len(numbers)//2
        return group(numbers[:mid])+group(numbers[mid:])
    out=[]
    for p in numbers:
        obj=response["p"+str(p)]
        if obj is None:
            out.append((p,None)); continue
        head=obj["headRefOid"]
        pages=obj.pop("files",None)
        if not isinstance(pages,dict) or not isinstance(pages.get("nodes"),list) or any(not isinstance(n,dict) or not isinstance(n.get("path"),str) for n in pages["nodes"]):
            out.append((p,fallback_files(p,obj,"missing GraphQL file connection"))); continue
        paths=[n["path"] for n in pages["nodes"]]
        total=pages["totalCount"]
        while pages["pageInfo"]["hasNextPage"]:
            cursor=pages["pageInfo"]["endCursor"]
            assert cursor
            nxt=gql(data(p,"headRefOid",cursor))["p"+str(p)]
            if nxt is None or nxt["headRefOid"]!=head: raise RuntimeError(f"head moved while paginating PR {p}")
            pages=nxt.get("files")
            if not isinstance(pages,dict) or not isinstance(pages.get("nodes"),list) or any(not isinstance(n,dict) or not isinstance(n.get("path"),str) for n in pages["nodes"]):
                break
            assert pages["totalCount"]==total and pages["pageInfo"]["endCursor"]!=cursor
            paths.extend(n["path"] for n in pages["nodes"])
        if not isinstance(pages,dict) or not isinstance(pages.get("nodes"),list) or any(not isinstance(n,dict) or not isinstance(n.get("path"),str) for n in pages["nodes"]):
            out.append((p,fallback_files(p,obj,"missing paginated file connection"))); continue
        obj["full_changed_file_list"]=len(set(paths))==total and len(paths)==total
        obj["changed_file_count"]=total
        obj["paths"]=paths
        out.append((p,obj))
    return out


def check_heads(heads):
    result={}
    def batch(chunk):
        selectors=[]
        for i,oid in enumerate(chunk):
            selectors.append('c%d:object(oid:"%s"){oid}'%(i,oid))
            selectors.extend('f%d_%d:object(expression:"%s:%s"){oid}'%(i,k,oid,p) for k,p in enumerate(TARGETS))
        try: obj=gql(" ".join(selectors))
        except (RuntimeError,subprocess.TimeoutExpired) as ex:
            if len(chunk)==1 or "rate limit" in str(ex).lower(): raise
            mid=len(chunk)//2;batch(chunk[:mid]);batch(chunk[mid:]);return
        for i,oid in enumerate(chunk):
            if (obj.get("c"+str(i)) or {}).get("oid")!=oid: result[oid]=None
            else: result[oid]={p:obj["f%d_%d"%(i,k)]["oid"] for k,p in enumerate(TARGETS) if obj.get("f%d_%d"%(i,k))}
    for off in range(0,len(heads),12): batch(heads[off:off+12])
    return result


def shard(part):
    source=read(Path("input/population.json.gz"))
    numbers=sorted(int(k) for k in source["rows"] if int(k)%4==part)
    original=read(Path("input/original-shard.json.gz"))
    changed_rows={}
    matches={}
    unresolved=[]
    uncommon={}
    for key,row in original.items():
        if (int(key) not in numbers or row["number"]!=int(key)
                or row["initial_head"]!=source["rows"][key]["headRefOid"]):
            raise ValueError("original changed-path row is from another population")
        changed_rows[key]=row
        hits=sorted(set(row["paths"])&set(TARGETS))
        if hits: matches[key]=hits
        if row["baseRefName"]!="main" or not row["full_changed_file_list"] or physical_history_required(source):
            uncommon[row["headRefOid"]]=int(key)
    outstanding=[n for n in numbers if str(n) not in changed_rows]
    print("ORIGINAL_ROWS_RESTORED",len(changed_rows),len(outstanding),flush=True)
    for off in range(0,len(outstanding),48):
        batch=outstanding[off:off+48]
        for n,row in group(batch):
            if row is None: unresolved.append(n); continue
            old=source["rows"][str(n)]
            row["initial_head"]=old["headRefOid"]
            if row["headRefOid"]!=old["headRefOid"]: row["head_changed_since_inventory"]=True
            changed_rows[str(n)]=row
            hits=sorted(set(row["paths"])&set(TARGETS))
            if hits: matches[str(n)]=hits
            if row["baseRefName"]!="main" or not row["full_changed_file_list"] or physical_history_required(source):
                uncommon[row["headRefOid"]]=n
        if off%1440==0:
            dump(OUT/f"shard-{part}-rows.json.gz",changed_rows)
            print("FILES_PREFIX",part,len(changed_rows),len(numbers),len(matches),flush=True)
    odd=check_heads(sorted(uncommon))
    reports={"part":part,"observed":now(),"expected":len(numbers),"checked":len(changed_rows),
             "unresolved_prs":unresolved,"changed_path_hits":matches,"non_main_or_historical_heads":odd,
             "complete":not unresolved and len(changed_rows)==len(numbers) and all(x is not None for x in odd.values())}
    dump(OUT/f"shard-{part}-rows.json.gz",changed_rows);dump(OUT/f"shard-{part}-report.json.gz",reports)
    print("SIGNED_PATH_CENSUS",json.dumps(reports,separators=(",",":")),flush=True)
    if not reports["complete"]: raise SystemExit("Unresolved heads require reconciliation")


def close():
    source=read(Path("input/population.json.gz"))
    actual={}
    reports=[]
    for part in range(4):
        items=list(Path("input").rglob(f"shard-{part}-rows.json.gz"))
        rs=list(Path("input").rglob(f"shard-{part}-report.json.gz"))
        assert len(items)==len(rs)==1
        chunk=read(items[0]);report=read(rs[0])
        assert report["complete"] and not set(actual)&set(chunk)
        actual.update(chunk);reports.append(report)
    assert set(actual)==set(source["rows"])
    since=source["start"]; changed_count=0
    for _ in range(6):
        begin=now()
        updated={}
        delta(updated,since)
        changed=[int(n) for n,row in updated.items() if n not in actual or row["headRefOid"]!=actual[n]["headRefOid"]]
        for off in range(0,len(changed),32):
            for n,row in group(changed[off:off+32]):
                if row is None: raise ValueError("unreadable changed PR "+str(n))
                actual[str(n)]=row
        # Closed and merged transitions need reconciliation even when their head is unchanged.
        for n,value in updated.items():
            for k in ("state","updatedAt","mergedAt","baseRefName"):
                actual[n][k]=value[k]
        cutoff=(datetime.now(timezone.utc)-timedelta(days=3)).isoformat(timespec="seconds").replace("+00:00","Z")
        actual={k:v for k,v in actual.items() if v["state"]=="OPEN" or v.get("mergedAt") and v["mergedAt"]>=cutoff}
        changed_count+=len(changed)
        live=gql("pullRequests(states:OPEN){totalCount}")["pullRequests"]["totalCount"]
        observed=sum(v["state"]=="OPEN" for v in actual.values())
        if live==observed: break
        since=begin;time.sleep(2)
    result={"observed":now(),"provider_open":live,"captured_open":observed,"recent_merge_cutoff":cutoff,
            "complete_population":live==observed,"original_sha256":ORIGINAL_HASH,
            "changed_file_rows":len(actual),"updated_heads_since_snapshot":changed_count,"targets":TARGETS,
            "uncapped_complete_changed_file_lists":sum(v["full_changed_file_list"] for v in actual.values()),
            "matches":{k:sorted(set(v["paths"])&set(TARGETS)) for k,v in actual.items() if set(v["paths"])&set(TARGETS)}}
    head=json.loads(gh(["repos/"+OWNER+"/"+REPO+"/git/ref/heads/main"]))["object"]["sha"]
    if head != source["base"]:
        history={path:canonical_history(head,path) for path in TARGETS}
        source["canonical_main_history"]={path:item[0] for path,item in history.items()}
        source["canonical_history_source"]={path:item[1] for path,item in history.items()}
    result["canonical_base"]=head
    result["canonical_files"]=check_heads([head])[head]
    if result["canonical_files"] is None:
        raise ValueError("Final immutable canonical commit is unavailable")
    unusual=sorted({v["headRefOid"] for v in actual.values() if v["baseRefName"]!="main" or not v["full_changed_file_list"] or physical_history_required(source)})
    cached = {}
    for report in reports:
        for oid, paths in report["non_main_or_historical_heads"].items():
            if oid in cached and cached[oid] != paths:
                raise ValueError("Conflicting path results for immutable head " + oid)
            cached[oid] = paths
    cached.update(check_heads([oid for oid in unusual if oid not in cached]))
    result["non_main_or_historical_heads"]={oid:cached[oid] for oid in unusual}
    result["canonical_main_history"]=source["canonical_main_history"]
    result["canonical_history_source"]=source["canonical_history_source"]
    result["canonical_history_complete"]=all(value is not None for value in source["canonical_main_history"].values())
    result["complete"]=live==observed and all(x is not None for x in result["non_main_or_historical_heads"].values())
    dump(OUT/"all-current-pr-changed-files.json.gz",actual)
    dump(OUT/"verified-census.json.gz",result)
    print("FULL_PATH_CENSUS",json.dumps(result,separators=(",",":")),flush=True)
    if not result["complete"]: raise SystemExit("Population moved; final delta must be reconciled")


if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="recover3":
        restore_originals()
        shard(3)
    elif mode=="inventory": inventory()
    elif mode=="shard": shard(int(sys.argv[2]))
    elif mode=="close": close()
    else: raise ValueError("unknown mode")
