"""Preserve a checked ZIP and live filing observations while the branch audit runs."""
import base64
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import urllib.parse
import urllib.request
import zipfile

root=Path("research/math-fleet/workers/w854/publication")
manifest=json.loads((root/"next-forward-band"/"request.json").read_text(encoding="utf-8"))
original=root/"accepted-slope-pair"/"original"
archive=manifest["archive"]
original.mkdir(parents=True,exist_ok=True)
def gh(endpoint):
    return subprocess.check_output(["gh","api", endpoint])
prefix="repos/tharunekam/math-work/"
checked_commit="e336f8004435f38bc641bbd041d4efa67bc7ea9a"
stock=json.loads(gh(prefix+"actions/runs/47722870712"))
assert stock["conclusion"]=="success" and stock["head_sha"]==checked_commit
zip_bytes=gh(prefix+"actions/artifacts/"+str(archive["id"])+"/zip")
assert len(zip_bytes)==archive["size"] and hashlib.sha256(zip_bytes).hexdigest()==archive["sha256"]
print("W854_ORIGINAL_ZIP="+base64.b64encode(zip_bytes).decode(), flush=True)
with zipfile.ZipFile(io.BytesIO(zip_bytes)) as opened:
    assert opened.testzip() is None
    for row in manifest["originals"]:
        name=row["key"]+".verdict.json"
        v=json.loads(opened.read(name))
        assert v["file"]==row["path"] and v["verdict"]=="accepted" and v["ok"] and v["errors"]==[]
        assert opened.read(row["key"]+".exit").strip()==b"0"
    for name in opened.namelist():
        if "/" not in name and (name.endswith((".verdict.json",".lint.json",".command",".stdout",".stderr",".exit"))
                or name in {"sources.sha256","lean-version.txt","clean.commit","clean-commit.txt"}):
            (original/name).write_bytes(opened.read(name))
commit=subprocess.check_output(["git","hash-object","-t","commit",str(original/"clean.commit")],text=True).strip()
assert commit==(original/"clean-commit.txt").read_text().strip()
observations={"archive_sha256":archive["sha256"],"paths":manifest["current_paths"],"observed":datetime.datetime.now(datetime.timezone.utc).isoformat()}
for key,endpoint,extras in [("signed","/api/queue",{}),("pending","/api/pending",{"by":"tharunekam"}),
                            ("other_pending","/api/pending",{"by":"julianibarz"})]:
    params={"view":"earliest","paths":",".join(manifest["current_paths"]),**extras}
    url="https://lefttosolve.com"+endpoint+"?"+urllib.parse.urlencode(params)
    try:
        req=urllib.request.Request(url,headers={"User-Agent":"math-work-proof-priority-audit/1.0","Accept":"application/json"})
        with urllib.request.urlopen(req,timeout=30) as response:
            data=response.read()
        observations[key]={"url":url,"sha256":hashlib.sha256(data).hexdigest(),"body":data.decode()}
        print("LIVE_RECEIPTS",key,data.decode(),flush=True)
    except Exception as error:
        observations[key]={"url":url,"error":repr(error)}
(root/"accepted-slope-pair"/("official-queue-"+os.environ["GITHUB_RUN_ID"]+".json")).write_text(
    json.dumps(observations,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
