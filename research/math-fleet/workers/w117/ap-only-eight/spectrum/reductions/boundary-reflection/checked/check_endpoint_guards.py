"""Check the signed reflection theorem against the already checked original model objects."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import zipfile

repo, output = (Path(s).resolve() for s in sys.argv[1:])
root=repo/"research/math-fleet/workers/w117"
prefix="research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/boundary-reflection/checked"
output.mkdir(parents=True,exist_ok=True)
def digest(raw):
    return hashlib.sha256(raw).hexdigest()

for label,number,expected in [
    ("global-five",15987885948,"38b136f04c0dea6a982ef6b15395bc30aa66c74b952ea00f5fd2a134be6bb2cf"),
    ("endpoint-exact",15990019264,"4392984470671900c59f99ea604b5eb6e795e485edc394aa4c4832f04480cb8f")
]:
    path=f"/repos/tharunekam/math-work/actions/artifacts/{number}/zip"
    data=subprocess.run(["gh","api",path],capture_output=True,check=True).stdout
    assert digest(data)==expected
    (output/(label+".zip")).write_bytes(data)
    if label=="endpoint-exact":
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            body=archive.read("evidence/EndpointReflectionIff.olean")
            assert digest(body)=="e9cb5a610a4d83a480e60478d21bfc25f79e7852d81a3ba74b0e4206baa59307"
            (output/"EndpointReflectionIff.olean").write_bytes(body)
original=(root/"chunk-verification/verified/linked-eight/original/eight.zip").read_bytes()
assert digest(original)=="c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755"
with zipfile.ZipFile(io.BytesIO(original)) as archive:
    for name in ("KernelBridge","OriginalBridge"):
        (output/(name+".olean")).write_bytes(archive.read("formal/"+name+".olean"))
    packed=archive.read("evidence/link-evidence/linked-cut-objects.tar.xz")
    with tarfile.open(fileobj=io.BytesIO(packed),mode="r:xz") as inner:
        (output/"PureCut.olean").write_bytes(inner.extractfile("PureCut.olean").read())
shutil.copyfile(repo/prefix/"EndpointGuards.lean",output/"EndpointGuards.lean")
subprocess.run([sys.executable,str(root/"ap-only-eight/compile_module.py"),"EndpointGuards"],cwd=output,check=True)
