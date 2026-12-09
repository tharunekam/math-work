import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import urllib.error
import urllib.request
import zipfile

repository = "tharunekam/math-work"
run = 48033938388
artifact = 16186220303
expected = "6c161a4d01c9b7596175bc6c409a0dcbd277e7f9b0614bacca1cd85a7dcf4b52"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, message, headers, url):
        return None

api = urllib.request.build_opener(NoRedirect)
endpoint = "https://api.github.com/repos/" + repository + "/actions/artifacts/" + str(artifact) + "/zip"
request = urllib.request.Request(endpoint, headers={
    "Authorization": "Bearer " + os.environ["GH_TOKEN"],
    "Accept": "application/vnd.github+json",
    "User-Agent": "math-work-receipt-verifier",
})
try:
    with api.open(request, timeout=30) as first:
        blob = first.read()
except urllib.error.HTTPError as err:
    if err.code not in (301, 302, 303, 307, 308):
        raise
    location = err.headers["Location"]
    assert location.startswith("https://")
    with urllib.request.urlopen(location,timeout=45) as stored:
        blob = stored.read()
assert len(blob) == 12543 and hashlib.sha256(blob).hexdigest() == expected
root = Path("receipt")
root.mkdir(exist_ok=True)
(root/"original.zip").write_bytes(blob)
members = {}
with zipfile.ZipFile(io.BytesIO(blob)) as archive:
    assert archive.testzip() is None
    for row in archive.infolist():
        if row.is_dir():
            continue
        name = PurePosixPath(row.filename)
        assert not name.is_absolute() and ".." not in name.parts and str(name) not in members
        original = archive.read(row)
        members[str(name)] = original
assert len(members) == 13
verdicts = []
exits = {}
for name, data in members.items():
    try:
        item = json.loads(data)
    except (ValueError, UnicodeError):
        item = None
    if isinstance(item,dict) and item.get("verdict") == "accepted":
        assert item["ok"] and item["errors"] == [] and item["theorem"] == "OMA.solution"
        assert item["target"] == "OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1"
        assert item["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
        verdicts.append(name)
    if "exit" in PurePosixPath(name).name and data.strip() == b"0":
        exits[name] = 0
assert verdicts and exits, (list(members), verdicts, exits)
manifest = {"repository":repository,"run":run,"job":147365759835,"artifact":artifact,
            "zip_sha256":expected,"zip_bytes":len(blob),"members":{},"verdicts":verdicts,"raw_zero_exits":exits}
for name, data in sorted(members.items()):
    manifest["members"][name] = {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
(root/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
print("ORIGINAL_ZIP_MANIFEST "+json.dumps(manifest,separators=(",",":")))
encoded=base64.b64encode(blob).decode("ascii")
for i in range(0,len(encoded),768):
    print("ORIGINAL_ZIP_PART "+str(i//768)+" "+encoded[i:i+768])
