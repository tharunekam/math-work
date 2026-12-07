"""Archive the original pre-kernel result and its exact upstream lint diagnostics."""
import hashlib
import json
import os
from pathlib import Path
from urllib.request import Request, urlopen
import zipfile

out=Path("historical")
out.mkdir(exist_ok=True)
url="https://api.github.com/repos/tharunekam/math-work/actions/artifacts/16049166679/zip"
request=Request(url,headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"User-Agent":"w402-stock-recovery"})
with urlopen(request,timeout=60) as response:
    raw=response.read()
if len(raw)!=110858 or hashlib.sha256(raw).hexdigest()!="7d30920ed62a14b66d6693dc39feb7751630400cc02092366b13f2645d641f94":
    raise ValueError("original archive differs")
archive=out/"47772691989.zip"
archive.write_bytes(raw)
with zipfile.ZipFile(archive) as source:
    [name]=[name for name in source.namelist() if name.endswith("Leaf-lint.json")]
    lint=source.read(name)
    (out/"Leaf-lint.json").write_bytes(lint)
    finding=json.loads(lint)
    if finding["ok"] is not False: raise ValueError("original verdict differs")
    print("ORIGINAL_47772691989_LINT "+json.dumps(finding,ensure_ascii=True),flush=True)
