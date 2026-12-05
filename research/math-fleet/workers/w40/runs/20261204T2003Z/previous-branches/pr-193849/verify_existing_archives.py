import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, io, json, os, pathlib, re, subprocess, time, zipfile
WORK="tharunekam/math-work"
UP="lefttosolve2/open-math-agents"
FORK="tharunekam/open-math-agents"
def get(repo,path,raw=False):
    for n in range(3):
        cmd=["gh","api"]
        if raw:cmd+=["-H","Accept: application/vnd.github.raw+json"]
        cp=subprocess.run(cmd+["repos/"+repo+"/"+path],capture_output=True,timeout=85)
        if cp.returncode==0:return cp.stdout
        if n==2:raise RuntimeError("GitHub API unavailable: "+str(re.findall(rb"HTTP \d{3}",cp.stderr)))
        time.sleep(n+1)
def api(repo,path):return json.loads(get(repo,path))
def sha(data):return hashlib.sha256(data).hexdigest()
def member(z,info):return z.read(info)
def archive(art, records):
    log={"id":art["id"],"name":art["name"],"expected_sha256":art["digest"],"workflow":art["workflow_run"],"records":[]}
    raw=get(WORK,"actions/artifacts/"+str(art["id"])+"/zip")
    assert "sha256:"+sha(raw)==art["digest"] and len(raw)==art["size_in_bytes"]
    log.update(verified_zip_sha256=sha(raw),verified_zip_bytes=len(raw))
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        files={f.filename:member(z,f) for f in z.infolist() if not f.is_dir()}
        hashes={name:sha(data) for name,data in files.items()}
        for rec in records:
            truth=rec["verdict"]
            vfile=[n for n,h in hashes.items() if h==rec["verdict_sha256"]]
            assert vfile and all(json.loads(files[n])==truth for n in vfile), "mismatched original verdict"
            source=[n for n,h in hashes.items() if h==rec["submitted_source_sha256"]]
            inventories=[n for n,d in files.items() if rec["submitted_source_sha256"].encode() in d]
            assert source or inventories, "source provenance missing in original artifact"
            assert truth["file"]==rec["source"] and truth["ok"] and truth["verdict"]=="accepted" and not truth["errors"]
            raw_check=[]
            for name, data in files.items():
                if not name.lower().endswith((".json",".txt")): continue
                if not any(k in name.lower() for k in ["receipt","tim","exit","command","provenance","return","status"]): continue
                if len(data)<1750 and (b"check.sh" in data or data.strip() in [b"0",b"0.0"]):raw_check.append({"member":name,"text":data.decode(errors="replace")})
            log["records"].append({"sequence":rec["sequence"],"file":rec["source"],"verdict_members":vfile,"matching_source_members":source,"matching_source_inventories":inventories,"checker_exit_or_command":raw_check[:6],"verdict_sha256":rec["verdict_sha256"],"verdict":truth["verdict"],"target":truth["target"]})
        log["members"]=len(files)
    return log
def trusted(r): return r["path"]==".github/workflows/batch-pr.yml" and r["head_branch"]=="main" and r["repository"]["full_name"]==r["head_repository"]["full_name"]==UP
e=json.loads(pathlib.Path(os.environ["INPUT"]).read_bytes()); rows=e["records"]
groups={}
for row in rows:
    aid=row["receipt"].get("artifact") or 15889064442
    groups.setdefault(aid,[]).append(row)
rep={"run":os.environ["GITHUB_RUN_ID"],"archive_results":[],"current_inputs":{},"gaps":[]}
with cf.ThreadPoolExecutor(max_workers=5) as pool:
    fut={pool.submit(archive,a,groups[a["id"]]):a for a in e["archives"]}
    for f,a in fut.items():
        try:rep["archive_results"].append(f.result())
        except Exception as ex:rep["gaps"].append([a["id"],str(ex)])
pr=api(UP,"pulls/193849"); rep["pr"]={k:pr[k] for k in ("number","state","merged","draft","mergeable","mergeable_state","created_at","updated_at","changed_files","comments","review_comments","title")};rep["pr"].update(head=pr["head"]["sha"],author=pr["user"]["login"],fork=pr["head"]["repo"]["full_name"],branch=pr["head"]["ref"])
assert rep["pr"]["head"]==e["submitted_head"] and rep["pr"]["changed_files"]==9 and not pr["merged"]
base=api(UP,"commits/main");rep["current_canonical_main"]=base["sha"]
mainroot=api(UP,"git/trees/"+base["commit"]["tree"]["sha"]);assert not mainroot["truncated"]
forkhead=api(FORK,"git/commits/"+e["submitted_head"])
rep["fork_parent"]=[p["sha"] for p in forkhead["parents"]]
forkroot=api(FORK,"git/trees/"+forkhead["tree"]["sha"]);assert not forkroot["truncated"]
roots=[(UP,mainroot),(FORK,forkroot)]
directories={}
for repo,root in roots:
    for name in (["data","tools","proofs","reductions"] if repo==UP else ["proofs","reductions"]):
        ref=next(d["sha"] for d in root["tree"] if d["path"]==name)
        tree=api(repo,"git/trees/"+ref);assert not tree["truncated"]
        directories[repo,name]={f["path"]:f["sha"] for f in tree["tree"]}
        rep.setdefault("pinned_directory_trees",{}).setdefault(repo,{})[name]=ref
for path,original in e["reduction_audit"]["inputs"].items():
    group,leaf=path.split("/",1)
    actual=directories[UP,group].get(leaf)
    rep["current_inputs"][path]={"checked":original,"current":actual,"matches":actual==original}
rep["paths"]=[]
for row in rows:
    group,leaf=row["source"].split("/")
    source=directories[FORK,group][leaf]
    assert source==row["submitted_git_blob"]
    rep["paths"].append({"file":row["source"],"submitted_blob":source,"canonical_at_path":directories[UP,group].get(leaf)})
try:
    runs=api(UP,"actions/workflows/batch-pr.yml/runs?per_page=12")["workflow_runs"]
    rep["batch_queue_runs"]=[]
    checked_logs=0
    for r in runs:
        if not trusted(r):continue
        short={k:r[k] for k in ["id","status","conclusion","created_at","head_sha","event"]}
        if r["status"] in ["in_progress","queued","waiting"] or checked_logs<2:
            jobs=api(UP,"actions/runs/"+str(r["id"])+"/jobs?per_page=100")["jobs"]
            shard=[j for j in jobs if re.search(r"\(1\)$",j["name"])]
            short["shard_1"]=[{k:j[k] for k in ("id","name","status","conclusion","started_at","completed_at","html_url")} for j in shard]
            for j in shard:
                if j["status"]!="completed" or checked_logs>=2:continue
                checked_logs+=1
                try:
                    log=get(UP,"actions/jobs/"+str(j["id"])+"/logs")
                    lines=log.decode(errors="replace").splitlines()
                    short["log_sha256"]=sha(log)
                    short["exact_pr_or_head_lines"]=[l[:1200] for l in lines if re.search(r"(?<![0-9])193849(?![0-9])",l) or e["submitted_head"][:12] in l]
                except Exception as ex:short["log_gap"]=str(ex)
        rep["batch_queue_runs"].append(short)
except Exception as ex:rep["gaps"].append(["main batch loop",str(ex)])
rep["finished"]=dt.datetime.now(dt.timezone.utc).isoformat()
raw=(json.dumps(rep,ensure_ascii=True,indent=2)+"\n").encode()
pathlib.Path("nine-historical-verdict-archives.json").write_bytes(raw)
b=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
print("W40_GREEN_SHA",sha(raw))
for i in range(0,len(b),6000):print("W40_GREEN_CHUNK",i//6000,b[i:i+6000])