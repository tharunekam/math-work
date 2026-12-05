"""Preserve the exact original guarded checker ZIP, receipt, and submitted file bytes."""
import base64
import hashlib
import io
import json
from pathlib import Path
import subprocess
import time
import zipfile

repo = "tharunekam/math-work"
run, job = 47478872396, 145544772308
head = "2203cd4d41e0a2629cfee9b2bd455a3cc1f8d474"
name = "w40-witness-tape-repair-official-" + head

def api(path,binary=False):
    data=subprocess.check_output(["gh","api","repos/"+repo+"/actions/"+path],timeout=45)
    return data if binary else json.loads(data)

def emit(prefix,data):
    for i in range(0,len(data),7500):
        print(prefix+"_%03d="%(i//7500)+base64.b64encode(data[i:i+7500]).decode(),flush=True)
    print(prefix+"_SHA256="+hashlib.sha256(data).hexdigest(),flush=True)

for attempt in range(90):
    try:
        ar=api("runs/%d/artifacts?per_page=100"%run)
        matches=[x for x in ar["artifacts"] if x["name"]==name and not x["expired"]]
        if len(matches)==1:
            break
    except (OSError,subprocess.SubprocessError,ValueError):
        pass
    time.sleep(30)
else:
    raise RuntimeError("Missing original guarded artifact")
artifact=matches[0]
assert artifact["workflow_run"]["head_sha"]==head and artifact["workflow_run"]["id"]==run
runner=api("jobs/%d"%job)
assert runner["run_id"]==run and runner["name"]=="verify"
raw=api("artifacts/%d/zip"%artifact["id"],True)
assert artifact["digest"]=="sha256:"+hashlib.sha256(raw).hexdigest() and artifact["size_in_bytes"]==len(raw)
with zipfile.ZipFile(io.BytesIO(raw)) as archive:
    paths={Path(p).name:p for p in archive.namelist() if not p.endswith("/")}
    source=archive.read(paths["Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"])
    assert len(source)==362703 and hashlib.sha256(source).hexdigest()=="74d1313d481b0c5e1a70bf662aad0fb30461cd8cac28795826cf847c83e32e86"
    body={k:archive.read(paths[k]).decode() for k in ["verdict.json","lean-version.txt","command.txt","lint.json","batch-result.json"]}
receipt={"repository":repo,"run":run,"job":job,"workspace_commit":head,"artifact_id":artifact["id"],"artifact_name":name,
         "zip_sha256":hashlib.sha256(raw).hexdigest(),"source_sha256":hashlib.sha256(source).hexdigest(),
         "actual_verdict":json.loads(body["verdict.json"]),"original_members":body}
doc=(json.dumps(receipt,sort_keys=True,indent=2)+"\n").encode()
Path("original-guarded-archive.zip").write_bytes(raw)
Path("original-guarded-receipt.json").write_bytes(doc)
emit("W40_ORIGINAL_FIXED_ZIP",raw)
emit("W40_ORIGINAL_FIXED_RECEIPT",doc)
