"""Read the first failed compact-catalogue chunk from the unmodified original ZIP."""
import hashlib
import io
import json
import os
from pathlib import Path
import urllib.request
import zipfile

artifact = 16046972471
url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{artifact}/zip"
headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json"}
class ScopedRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        result = super().redirect_request(req, fp, code, msg, headers, newurl)
        if result is not None:
            result.remove_header("Authorization")
        return result
opener = urllib.request.build_opener(ScopedRedirect())
with opener.open(urllib.request.Request(url,headers=headers),timeout=60) as response:
    data = response.read()
digest = hashlib.sha256(data).hexdigest()
if len(data) != 498920 or digest != "ac2b74375699be9390af1c46193c0f006afaa496d5c34e3d12612a86e47d6eb0":
    raise RuntimeError("original archive differs")
with zipfile.ZipFile(io.BytesIO(data)) as z:
    if z.testzip() is not None:
        raise RuntimeError("original archive CRC failure")
    names = [n for n in z.namelist() if n.endswith("NumericPhysicalPart00.log")]
    if len(names) != 1:
        raise RuntimeError(f"unexpected diagnostic members {names}")
    name = names[0]
    content = z.read(name)
target = Path("original-compact-diagnostic")
target.mkdir(exist_ok=True)
(target / "NumericPhysicalPart00.log").write_bytes(content)
record = {"artifact":artifact,"run":47762305356,"archive_sha256":digest,
          "member":name,"bytes":len(content),"sha256":hashlib.sha256(content).hexdigest()}
(target / "origin.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
print(content.decode("utf-8",errors="backslashreplace"))
