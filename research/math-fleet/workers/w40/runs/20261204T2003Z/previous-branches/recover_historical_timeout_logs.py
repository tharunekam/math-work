"""Read the producing official shard jobs; extract only actual PR/head and check timing evidence."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, json, os, pathlib, re, subprocess
UP = "lefttosolve2/open-math-agents"
def get(path):
    p = subprocess.run(["gh", "api", "repos/"+UP+"/"+path], capture_output=True, timeout=80)
    if p.returncode: raise RuntimeError("GitHub read unavailable")
    return p.stdout
def audit(row):
    pr,head,run,sn = row
    result={"pr":pr,"head":head,"run":run,"shard":sn,"job":None,"lines":[],"gaps":[]}
    try:
        jobs=json.loads(get(f"actions/runs/{run}/jobs?per_page=100"))["jobs"]
        sel=[j for j in jobs if j["name"]==f"check ({sn})"]
        assert len(sel)==1
        job=sel[0]
        result["job"]={k:job[k] for k in ["id","name","started_at","completed_at","conclusion","html_url"]}
        raw=get(f'actions/jobs/{job["id"]}/logs')
        result["log_bytes"]=len(raw)
        result["log_sha256"]=hashlib.sha256(raw).hexdigest()
        lines=raw.decode("utf-8-sig",errors="replace").splitlines()
        for j,line in enumerate(lines):
            if re.search(r"(?<![0-9])"+str(pr)+r"(?![0-9])",line) or head[:12] in line:
                if len(line)>2500:continue
                result["lines"].append({"line":j+1,"text":line})
        result["check_events"]=len(result["lines"])
    except Exception as e:result["gaps"].append(str(e))
    return result
inputs=json.loads(os.environ["INPUTS"])
with cf.ThreadPoolExecutor(max_workers=2) as pool: results=list(pool.map(audit,inputs))
raw=(json.dumps(results,ensure_ascii=True,indent=2)+"\n").encode()
pathlib.Path("historical-timeout-log-evidence.json").write_bytes(raw)
print("W40_HIST_SHA",hashlib.sha256(raw).hexdigest())
payload=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
for i in range(0,len(payload),6000):print("W40_HIST_CHUNK",i//6000,payload[i:i+6000])