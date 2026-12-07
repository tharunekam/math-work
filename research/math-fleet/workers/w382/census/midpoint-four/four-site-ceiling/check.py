"""Restore the accepted six-profile proof and check the new midpoint corollaries."""
import hashlib
import io
import json
from pathlib import Path
import os
import re
import shutil
import subprocess
import urllib.request
import zipfile

asset = 15945172647
url = f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{asset}/zip"
class ReadRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        result=super().redirect_request(req,fp,code,msg,headers,newurl)
        if result is not None:
            result.remove_header("Authorization")
        return result
opener=urllib.request.build_opener(ReadRedirect())
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
with opener.open(urllib.request.Request(url,headers=headers),timeout=90) as response:
    raw=response.read()
sha=lambda data:hashlib.sha256(data).hexdigest()
assert len(raw)==585520 and sha(raw)=="aef15b0ed3338683ae6c1e126f84f57c96832923b4f083a69f3a7cb3963c38c8"
root=Path(__file__).resolve().parent
build=Path(os.environ["RUNNER_TEMP"])/"four-midpoint-dense33"
build.mkdir(exist_ok=True)
receipt=root/"receipt"
receipt.mkdir(exist_ok=True)
with zipfile.ZipFile(io.BytesIO(raw)) as archive:
    assert archive.testzip() is None
    seen=set()
    for entry in archive.infolist():
        name=Path(entry.filename).name
        if not (name.endswith((".lean",".olean")) or name=="receipt.json"):
            continue
        assert name not in seen,name
        seen.add(name)
        (build/name).write_bytes(archive.read(entry))
report=json.loads((build/"receipt.json").read_bytes())
assert report["exit_status"]==0 and report["worker"]=="bdef23f050975328c4163f339fa40e364f249083"
for name,digest in report["source_sha256"].items():
    assert sha((build/name).read_bytes())==digest,name
assert (build/"Dense33Complete.olean").is_file()
source="FourSiteCeiling"
shutil.copyfile(root/(source+".lean"),build/(source+".lean"))
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
cmd=["lean","-j1","-DwarningAsError=true","-o",source+".olean",source+".lean"]
proc=subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),capture_output=True)
log=proc.stdout+proc.stderr
(receipt/"stdout.log").write_bytes(log)
print(log.decode(errors="replace"),flush=True)
assert proc.returncode==0
text=log.decode()
assert not re.search(r"(?m)\b(error|warning):|sorryAx",text)
axioms={}
for name,used in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text):
    axioms[name]=[s.strip() for s in used.split(",")]
    assert not set(axioms[name])-{"propext","Classical.choice","Quot.sound"}
for name in re.findall(r"'([^']+)' does not depend on any axioms",text):axioms[name]=[]
expected={"Erdos142Interval90.FourMidpoint."+n for n in
    ["prefix_of_nineteen","suffix_of_three","cap_four","cap_four_sharp"]}
assert set(axioms)==expected
record={"source_commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
    "original_run":47548750333,"original_artifact":asset,"archive_sha256":sha(raw),"version":version,
    "command":cmd,"exit_status":proc.returncode,"axioms":axioms,"stdout_sha256":sha(log),
    "source_sha256":sha((build/(source+".lean")).read_bytes()),
    "olean_sha256":sha((build/(source+".olean")).read_bytes())}
(receipt/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
shutil.copyfile(build/(source+".olean"),receipt/(source+".olean"))
print(json.dumps(record),flush=True)
