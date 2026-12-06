"""Check genuine final original objects with the prior historical guards and exact mirrored global obstruction."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import zipfile

repo, derived, output = (Path(p).resolve() for p in sys.argv[1:])
root=repo/"research/math-fleet/workers/w117/ap-only-eight"
reduction=root/"spectrum/reductions"
packet=reduction/"positive-cohorts/global-five-171-204/kernel-join"
output.mkdir(parents=True,exist_ok=True)
objects=derived/"objects"
receipt=derived/"receipt"
items=[
    ("global-five",15987885948,"38b136f04c0dea6a982ef6b15395bc30aa66c74b952ea00f5fd2a134be6bb2cf","verified/receipt/",["FiveRed","AllFiveOriginal"]),
    ("endpoint-reflection",15990019264,"4392984470671900c59f99ea604b5eb6e795e485edc394aa4c4832f04480cb8f","evidence/",["EndpointReflectionIff","EndpointReflection","EightHistorical"])
]
def digest(data):
    return hashlib.sha256(data).hexdigest()

checked={}
for category,artifact,checksum,prefix,names in items:
    endpoint=f"/repos/tharunekam/math-work/actions/artifacts/{artifact}/zip"
    raw=subprocess.run(["gh","api",endpoint],capture_output=True,check=True).stdout
    assert digest(raw)==checksum
    (output/(category+".zip")).write_bytes(raw)
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        for name in names:
            r=json.loads(archive.read(prefix+name+".json"))
            source=archive.read(prefix+name+".lean")
            obj=archive.read(prefix+name+".olean")
            assert r["exit"]==0 and digest(source)==r["source_sha256"] and digest(obj)==r["object_sha256"]
            assert r["stdout"]==archive.read(prefix+name+".log").decode()
            assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in r["lean"]
            if name in ("FiveRed","AllFiveOriginal"):
                assert (receipt/(name+".lean")).read_bytes()==source
                assert digest((receipt/(name+".olean")).read_bytes())==digest(obj)
            if name=="EndpointReflectionIff":
                assert (reduction/"boundary-reflection/checked/EndpointReflectionIff.lean").read_bytes()==source
                (objects/(name+".olean")).write_bytes(obj)
            checked[name]=r
shutil.copyfile(packet/"HistoricalFive171.lean",receipt/"HistoricalFive171.lean")
env=dict(os.environ,LEAN_PATH=str(objects)+os.pathsep+os.environ["LEAN_PATH"])
subprocess.run([sys.executable,str(root/"compile_module.py"),"HistoricalFive171"],env=env,cwd=receipt,check=True)
final=json.loads((receipt/"HistoricalFive171.json").read_bytes())
assert final["exit"]==0
needed=["normalized_reflected_five","mirrored_five_forces_pair"]+[f"historical{i}" for i in range(119,178)]
assert all(f"'W117Five171Historical.{name}' depends on axioms:" in final["stdout"] for name in needed)
checked["HistoricalFive171"]=final
for ext in ["lean","olean","json","log"]:
    shutil.copyfile(receipt/("HistoricalFive171."+ext),output/("HistoricalFive171."+ext))
(output/"checked.json").write_text(json.dumps(checked,indent=2)+"\n")
