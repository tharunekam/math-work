import base64, concurrent.futures as cf, datetime, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, zipfile
UP="lefttosolve2/open-math-agents"
def gh(route, raw=False):
    for attempt in range(3):
        cmd=["gh","api"]
        if raw: cmd+=["-H","Accept: application/vnd.github.raw+json"]
        p=subprocess.run(cmd+["repos/"+UP+"/"+route],capture_output=True,timeout=85)
        if p.returncode==0: return p.stdout
        if attempt==2: raise RuntimeError("GitHub read failed "+str(re.findall(rb"HTTP \d{3}",p.stderr)))
        time.sleep(1)
def api(route): return json.loads(gh(route))
def digest(buf): return hashlib.sha256(buf).hexdigest()
def now(): return datetime.datetime.now(datetime.timezone.utc).isoformat()
data=json.loads(pathlib.Path(os.environ["INPUT"]).read_bytes())
ids=set(data["proof_head_check_results"]["skipped"]+data["proof_head_check_results"]["no_recorded_check_run"])
seeds=[v for v in data["pull_requests"] if v["number"] in ids]
def pull(v):
    num=v["number"]; out={"number":num,"head":v["head"],"title":v["title"],"paths":v["files"],"gaps":[],"batches":[]}
    for field,route in [("pr","pulls/"+str(num)),("comments","issues/"+str(num)+"/comments?per_page=100"),("runs","actions/runs?event=pull_request&head_sha="+v["head"]+"&per_page=100")]:
        try:
            a=api(route)
            if field=="pr":
                out[field]={k:a.get(k) for k in ["state","merged","created_at","updated_at","mergeable","mergeable_state","changed_files","body","comments","review_comments"]}
                out[field].update(head=a["head"]["sha"],author=a["user"]["login"],head_repository=a["head"]["repo"]["full_name"],base_ref=a["base"]["ref"])
            elif field=="comments": out[field]=[{"by":c["user"]["login"],"url":c["html_url"],"body":c["body"]} for c in a]
            else: out[field]=[{k:s.get(k) for k in ["id","name","status","conclusion","head_sha","path","run_attempt","event","html_url","created_at"]} for s in a["workflow_runs"]]
        except Exception as e: out["gaps"].append([field,str(e)])
    return out
start=now()
with cf.ThreadPoolExecutor(max_workers=5) as pool: rows=list(pool.map(pull,seeds))
byhead={r["head"]:r for r in rows}
base=api("commits/main")["sha"]
report={"repository":UP,"base":base,"start":start,"rows":rows,"collections":[],"audit_run":os.environ["GITHUB_RUN_ID"],"gaps":[]}
def scan(name,raw):
    matches=0
    for line in raw.decode("utf8",errors="replace").splitlines():
        hits=[h for h in byhead if h in line]
        for h in hits:
            byhead[h]["batches"].append({"source":name,"line":line[:2200]}); matches+=1
    return matches
try:
    state=api("branches/merger-state")["commit"]["sha"]
    report["merger_state"]=state
    for name in ["done.list","queue.tsv"]:
        try:
            raw=gh("contents/"+name+"?ref="+state,True)
            if raw.startswith(b'{"') or raw.startswith(b'{\n'): raise ValueError("contents returned JSON instead of raw state")
            report["collections"].append({"file":name,"state":state,"bytes":len(raw),"sha256":digest(raw),"matches":scan("merger-state/"+name,raw)})
        except Exception as e: report["gaps"].append([name,str(e)])
except Exception as e: report["gaps"].append(["merger-state",str(e)])
try:
    arts=api("actions/artifacts?name=bcensus&per_page=6")["artifacts"]
    cens=None
    for a in arts:
        if a["expired"]: continue
        wr=api("actions/runs/"+str(a["workflow_run"]["id"]))
        if wr["path"]==".github/workflows/batch-check.yml" and wr["event"] in ["workflow_dispatch","push","schedule"] and wr["head_branch"]=="main" and wr["repository"]["full_name"]==wr["head_repository"]["full_name"]==UP:
            cens=a; break
    assert cens is not None
    packed=gh("actions/artifacts/"+str(cens["id"])+"/zip")
    assert "sha256:"+digest(packed)==cens["digest"]
    rep={"archive_name":"bcensus","artifact":cens["id"],"run":cens["workflow_run"]["id"],"created":cens["created_at"],"bytes":len(packed),"sha256":digest(packed),"members":[]}
    report["collections"].append(rep)
    with zipfile.ZipFile(io.BytesIO(packed)) as z:
        for item in z.infolist():
            if item.is_dir(): continue
            raw=z.read(item)
            rep["members"].append({"name":item.filename,"bytes":len(raw),"matches":scan("bcensus/"+item.filename,raw)})
except Exception as e: report["gaps"].append(["bcensus",str(e)])
report["finished"]=now()
raw=(json.dumps(report,ensure_ascii=True,indent=2)+"\n").encode()
pathlib.Path("absent-exact-head-checks.json").write_bytes(raw)
payload=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
print("W40_ABSENT_SHA",digest(raw))
for i in range(0,len(payload),6000): print("W40_ABSENT_CHUNK",i//6000,payload[i:i+6000])
