"""Recover the original two ARM compiler archives, preserving each stream byte for byte."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
from urllib.parse import urlparse
from urllib.request import HTTPRedirectHandler, Request, build_opener
from zipfile import ZipFile

class Redirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        redirect = super().redirect_request(req, fp, code, msg, headers, newurl)
        if redirect is not None and urlparse(req.full_url).netloc != urlparse(newurl).netloc:
            redirect.remove_header("Authorization")
        return redirect

here=Path(__file__).resolve().parent
out=Path("original-recovery")
out.mkdir(exist_ok=True)
contract=json.loads((here/"inputs.json").read_bytes())
for record in contract["runs"]:
    url="https://api.github.com/repos/tharunekam/math-work/actions/artifacts/"+str(record["artifact"])+"/zip"
    req=Request(url,headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"User-Agent":"w402-original-archive-reader"})
    with build_opener(Redirect()).open(req,timeout=90) as rsp:
        original=rsp.read()
    assert len(original)==record["bytes"] and hashlib.sha256(original).hexdigest()==record["sha256"]
    location=out/str(record["run"])
    location.mkdir()
    (location/"original.zip").write_bytes(original)
    with ZipFile(io.BytesIO(original)) as archive:
        assert archive.testzip() is None
        byname={}
        for info in archive.infolist():
            if info.is_dir():
                continue
            name=PurePosixPath(info.filename).name
            if name.endswith((".json",".stdout",".stderr")):
                assert name not in byname, name
                byname[name]=info.filename
        for key in contract["required"]:
            assert key+".json" in byname or key+".json" not in byname and key=="SelectedChildren" and record["run"]==47744665473, key
        print("ORIGINAL_ARCHIVE "+json.dumps(record,sort_keys=True),flush=True)
        summary=[]
        for name,inside in sorted(byname.items()):
            raw=archive.read(inside)
            (location/name).write_bytes(raw)
            if name.endswith(".json") and name!="all-modules.json":
                try:
                    row=json.loads(raw)
                except (ValueError,UnicodeDecodeError):
                    continue
                if not all(key in row for key in ["passed","exit","source","reports","version"]):
                    continue
                summary.append({"name":name[:-5],**row})
                if not row["passed"] or name[:-5] in contract["required"]:
                    for suffix in (".json",".stdout",".stderr"):
                        item=name[:-5]+suffix
                        if item in byname:
                            payload=archive.read(byname[item])
                            print("W402_ORIGINAL_MEMBER "+json.dumps({"run":record["run"],"name":item,
                              "sha256":hashlib.sha256(payload).hexdigest(),"bytes":len(payload),
                              "base64":base64.b64encode(payload).decode()}),flush=True)
        (location/"diagnostics.json").write_text(json.dumps(summary,indent=2)+"\n")
        print("ORIGINAL_SUMMARY "+json.dumps({"run":record["run"],"modules":len(summary),
              "accepted":[r["name"] for r in summary if r["passed"]],
              "failed":[r["name"] for r in summary if not r["passed"]]}),flush=True)
