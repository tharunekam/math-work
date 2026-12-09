"""Read immutable prior artifacts and expose their exact public proof diagnostics."""
from hashlib import sha256
from io import BytesIO
from pathlib import PurePosixPath
import json
import os
import urllib.parse
import urllib.request
from zipfile import ZipFile

class ArtifactRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, url):
        new=super().redirect_request(request,response,code,message,headers,url)
        if new and urllib.parse.urlsplit(url).netloc!=urllib.parse.urlsplit(request.full_url).netloc:
            new.remove_header("Authorization")
        return new

def get(artifact_id,digest):
    url=f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact_id}/zip"
    request=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
        "User-Agent":"math-work-public-lean-receipts","Accept":"application/vnd.github+json"})
    with urllib.request.build_opener(ArtifactRedirect()).open(request,timeout=60) as response:
        data=response.read()
    assert sha256(data).hexdigest()==digest, artifact_id
    with ZipFile(BytesIO(data)) as archive:
        assert archive.testzip() is None
        return {path:archive.read(path) for path in archive.namelist() if not path.endswith("/")}

def by_name(entries,name):
    return next(value for path,value in entries.items() if PurePosixPath(path).name==name)

case=get(16240977967,"52bfa4cf07e313610d0eda7043f2628fc5aef6c804e009bf0808aa15ae523852")
env=get(16238279988,"28480e046ae4c1ce68db850ec91f2f4bfd731d68b6d11571d8d1cec1fa504a87")
binding=json.loads(by_name(case,"binding.json"))
verdict=json.loads(by_name(case,"verdict.json"))
pin=json.loads(by_name(env,"bindings.json"))
assert binding["head"]==pin["canonical"]=="8067e130b577cab7f56ec9353ae7bbc1c494ca1a"
assert binding["base"]=="74bc0e1825c0f81917213c6adfa07a2db85eb747"
assert len(binding["ancestors"])==10 and sha256(by_name(case,"submitted.lean")).hexdigest()==binding["sha256"]=="67a25b8b8cdb1a58e261ab8830a944cd1188f9ee57fc542d3c50edd240e1cb9e"
assert int(by_name(case,"exit"))==0 and verdict["ok"] and verdict["verdict"]=="accepted" and verdict["theorem"]=="OMA.solution"
assert binding["target"]==verdict["target"] and binding["file"]==verdict["file"]
print("ORIGINAL_CLEAN_STOCK_RECEIPT",json.dumps({"binding":binding,"verdict":verdict,"environment":pin,
    "exit":0,"command":json.loads(by_name(case,"command.json"))},ensure_ascii=False),flush=True)

for artifact_id,digest,mod in (
    (16242507015,"bffa48ffde93e18c581f8a5e9044df45a8c20d2a86fc482c2cee6b29e359aba7","Force8191SupplierStrengthening"),
    (16242875128,"d32de4c676ca776b9f8c4636a793ff2c49df0c52042d1fd15c801049dc8b8169","Repeated41PointwiseLower")):
    entries=get(artifact_id,digest)
    for path,data in entries.items():
        if path.endswith((mod+"/compile.stdout",mod+"/compile.stderr")):
            print("ORIGINAL_RESEARCH_DIAGNOSTIC",path,json.dumps(data.decode("utf-8",errors="replace")[:16000],ensure_ascii=False),flush=True)
