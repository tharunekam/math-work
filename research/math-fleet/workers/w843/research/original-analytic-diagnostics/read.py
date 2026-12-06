"""Read original compiler archives and current priority for the verified W245 files."""
from datetime import datetime, timezone
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import sys
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import HTTPRedirectHandler, Request, build_opener, urlopen
from zipfile import ZipFile

here = Path(__file__).resolve().parent
plan = json.loads((here/"inputs.json").read_bytes())
out = Path(sys.argv[1]); out.mkdir(exist_ok=True)
class ArchiveRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req,fp,code,msg,headers,newurl)
        if new is not None:
            new.remove_header("Authorization")
        return new

opener = build_opener(ArchiveRedirect)
for item in plan["original_archives"]:
    base = "https://api.github.com/repos/tharunekam/math-work/actions/artifacts/"
    req = Request(base+str(item["id"])+"/zip",headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"W843-original-diagnostics","Accept":"application/vnd.github+json"})
    with opener.open(req,timeout=60) as response:
        archive = response.read()
    if len(archive)!=item["size_in_bytes"] or "sha256:"+sha256(archive).hexdigest()!=item["digest"]:
        raise ValueError("original archive digest mismatch")
    folder = out/str(item["id"]); folder.mkdir()
    (folder/"original.zip").write_bytes(archive)
    with ZipFile(BytesIO(archive)) as zipfile:
        if zipfile.testzip() is not None: raise ValueError("CRC mismatch")
        print("ORIGINAL",item["id"],item["digest"],zipfile.namelist(),flush=True)
        for name in zipfile.namelist():
            if not name.endswith(".log"): continue
            log = zipfile.read(name).decode("utf-8")
            if not re.search(r"\.lean:\d+:\d+: (?:warning|error):", log): continue
            (folder/(Path(name).name)).write_text(log,encoding="utf-8")
            print("COMPILER-STDOUT",name,"\n"+log,flush=True)

paths = plan["w245_paths"]
for name, extra in [("queue",{}),("pending",{"by":"no-author-"})]:
    base="https://www.lefttosolve.com/api/"+name
    query=urlencode({"view":"earliest","paths":",".join(paths),**extra})
    req=Request(base+"?"+query,headers={"User-Agent":"Mozilla/5.0 W843-formal-research","Accept":"application/json"})
    try:
        with urlopen(req,timeout=35) as response:
            status,headers,raw=response.status,response.headers,response.read()
    except HTTPError as e:
        status,headers,raw=e.code,e.headers,e.read()
    (out/(name+".json")).write_bytes(raw)
    print("W245",name,json.dumps({"observed":datetime.now(timezone.utc).isoformat(),"http":status,"date":headers.get("Date"),"sha256":sha256(raw).hexdigest(),"bytes":len(raw),"body":raw.decode("utf-8",errors="replace")[:12000]}),flush=True)
