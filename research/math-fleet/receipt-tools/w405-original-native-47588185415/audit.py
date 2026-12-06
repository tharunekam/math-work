"""Retain original GitHub Actions archives and time-stamped public priority responses."""
import base64
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from datetime import datetime, timezone
import urllib.parse
import urllib.request
import zipfile


PINS = json.loads(Path(__file__).with_name("request.json").read_text())
OUT = Path("originals")
OUT.mkdir(exist_ok=True)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def gh(path):
    return subprocess.check_output(["gh","api","--method","GET","repos/"+PINS["repository"]+"/"+path])


def document(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True)+"\n")


def original(case):
    label = case["key"]
    root = OUT / label
    root.mkdir(exist_ok=True)
    raw = gh("actions/artifacts/"+str(case["artifact"])+"/zip")
    assert len(raw) == case["bytes"] and sha(raw) == case["sha256"], label+" original archive"
    (root / "original.zip").write_bytes(raw)
    encoded = base64.b64encode(raw).decode()
    print("BEGIN VERIFIED ORIGINAL ZIP "+label+" "+sha(raw),flush=True)
    for i in range(0,len(encoded),4000):
        print(encoded[i:i+4000],flush=True)
    print("END VERIFIED ORIGINAL ZIP "+label,flush=True)
    descriptor = json.loads(gh("actions/runs/"+str(case["run"])+"/artifacts"))["artifacts"]
    matches = [x for x in descriptor if x["id"] == case["artifact"]]
    assert len(matches)==1
    meta=matches[0]
    assert meta["digest"]=="sha256:"+case["sha256"] and meta["size_in_bytes"]==len(raw)
    assert meta["workflow_run"]["head_sha"]==case["head"] and meta["workflow_run"]["id"]==case["run"]
    job = json.loads(gh("actions/jobs/"+str(case["job"])))
    assert job["run_id"]==case["run"] and job["head_sha"]==case["head"] and job["conclusion"]=="success"
    document(root/"artifact.json",meta)
    document(root/"job.json",job)
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        assert z.testzip() is None
        files={}
        for info in z.infolist():
            if info.is_dir():
                continue
            key=info.filename
            assert key not in files and "\\" not in key and ".." not in PurePosixPath(key).parts and not key.startswith("/")
            files[key]=z.read(info)
    index={k:{"bytes":len(v),"sha256":sha(v)} for k,v in files.items()}
    document(root/"all-members.json",index)
    manifest_count=0
    if "SHA256SUMS" in files:
        rows={}
        for line in files["SHA256SUMS"].decode().splitlines():
            m=re.fullmatch(r"([0-9a-f]{64}) [ *](?:\./)?(.+)",line)
            assert m and m[2] not in rows
            rows[m[2]]=m[1]
        assert set(rows)==set(files)-{"SHA256SUMS"}
        for key,digest in rows.items():
            assert sha(files[key])==digest,key
        manifest_count=len(rows)
    if "verdict" in case:
        path=case["verdict"]
        assert sha(files[path])==case["verdict_sha256"]
        (root/"verdict.json").write_bytes(files[path])
    if label=="w405":
        source=files[case["source"]]
        assert sha(source)==case["source_sha256"]
        assert hashlib.sha1(b"blob "+str(len(source)).encode()+b"\0"+source).hexdigest()==case["source_git"]
        v=json.loads(files["verdict.json"])
        assert v["file"]==PINS["paths"][0] and v["target"]=="OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1"
        assert v["theorem"]=="OMA.solution" and v["verdict"]=="accepted" and v["errors"]==[] and files["checker.exit"]==b"0\n"
        assert manifest_count and v["ok"] and "depends on axioms: [propext, Classical.choice, Quot.sound]" in v["log"]
        assert json.loads(files["inputs.json"])["worker"]==case["head"]
        assert files["command.txt"]==("bash /repo/tools/check.sh "+v["file"]+" /out/verdict.json\n").encode()
    elif label=="prime-power":
        v=json.loads(files[case["verdict"]])
        assert v["verification"]=="accepted" and v["source_commit"]==case["head"] and len(v["steps"])==83
        for name,rec in v["steps"].items():
            assert rec["exit"]==0 and sha(files["logs/"+name+".txt"])==rec["sha256"],name
    else:
        v=json.loads(files["check.json"])
        assert v["worker_commit"]==case["head"] and all(m["exit"]==0 for m in v["modules"].values())
        roots=[m for m in v["modules"] if re.fullmatch(r"Root\d+",m)]
        assert len(roots)==33
    result={"case":label,"source":case["head"],"run":case["run"],"job":case["job"],"artifact":case["artifact"],
            "archive_sha256":sha(raw),"archive_bytes":len(raw),"members":len(files),"verified_manifest_entries":manifest_count}
    document(root/"archive-audit.json",result)
    print("ORIGINAL ARCHIVE PASSED",json.dumps(result,sort_keys=True),flush=True)


def observe():
    paths=",".join(PINS["paths"])
    sites={"all-author-queue":"https://lefttosolve.com/api/queue?"+urllib.parse.urlencode({"view":"earliest","paths":paths}),
           "pending":"https://lefttosolve.com/api/pending?"+urllib.parse.urlencode({"view":"earliest","paths":paths}),
           "w405-desk":"https://lefttosolve.com/p/Erdos64.erdos_64.R1.H1.R1.H2.R3.H1/agent.txt",
           "submission":"https://lefttosolve.com/api/submit"}
    for label,url in sites.items():
        start=now()
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"Math-work read-only priority observation"}),timeout=18) as response:
                data=response.read()
                code=response.status
            (OUT/(label+".body")).write_bytes(data)
            record={"label":label,"url":url,"http":code,"bytes":len(data),"sha256":sha(data),"started_at":start,"finished_at":now()}
            print("PUBLIC OBSERVATION",json.dumps(record),flush=True)
            if len(data)<100000:
                print("BEGIN PUBLIC BODY "+label,flush=True)
                print(data.decode(errors="replace"),flush=True)
                print("END PUBLIC BODY "+label,flush=True)
        except Exception as exc:
            record={"label":label,"url":url,"error":str(exc),"started_at":start,"finished_at":now()}
        document(OUT/(label+".json"),record)


failures=[]
for i,case in enumerate(PINS["cases"]):
    try:
        original(case)
    except Exception as e:
        import traceback
        traceback.print_exc()
        failures.append({"case":case["key"],"error":repr(e)})
    if i==0:
        observe()
document(OUT/"failures.json",failures)
if failures:
    raise SystemExit(1)
