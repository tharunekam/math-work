"""Replay the original oversized range through the source-only publisher without writing a Git ref."""
from hashlib import file_digest, sha256
import json
from pathlib import Path
import shutil
import subprocess
import tarfile
import zipfile

from publication import compact_range

ROOT = Path("publication-replay")
ROOT.mkdir()
run = 47640793698
identifier = 15994636169
digest = "4c2e704f1899307498525da5af9b68d51870fad6f7fd0d184169ace0d8974fba"
archive_name = "kernel22-part-00.tar.gz"
receipt_name = "kernel22-part-00.json"
source = "90c1125afdcd7e8f3b1c4a9347c358ba22483bbf"
endpoint = f"repos/tharunekam/math-work/actions/artifacts/{identifier}"
metadata = json.loads(subprocess.check_output(["gh","api",endpoint]))
assert metadata["digest"] == "sha256:"+digest and metadata["name"] == "full22-kernel-part-0"
assert metadata["workflow_run"]["id"] == run and metadata["workflow_run"]["head_sha"] == source
path = ROOT/"original.zip"
with path.open("wb") as out:
    subprocess.run(["gh","api",endpoint+"/zip"],stdout=out,check=True)
with path.open("rb") as stream:
    assert file_digest(stream,"sha256").hexdigest() == digest
with zipfile.ZipFile(path) as archive:
    names = [n for n in archive.namelist() if Path(n).name == archive_name]
    assert len(names) == 1
    with archive.open(names[0]) as inp, (ROOT/archive_name).open("xb") as out:
        shutil.copyfileobj(inp,out)
with tarfile.open(ROOT/archive_name,"r:gz") as archive:
    data = archive.extractfile(receipt_name).read()
    (ROOT/receipt_name).write_bytes(data)
receipt = json.loads(data)
assert receipt["worker"] == source and receipt["index"] == 0 and receipt["exit_status"] == 0
assert receipt["root"] == "Full22Part00Catalogue" and len(receipt["groups"]) == 693
pieces = compact_range(ROOT/archive_name, ROOT/receipt_name, ROOT)
manifest = json.loads(pieces[-1].read_bytes())
combined = sha256()
for piece, descriptor in zip(pieces[:-2], manifest["chunks"], strict=True):
    data = piece.read_bytes()
    assert piece.name == descriptor["name"] and len(data) == descriptor["bytes"] <= 4*1024*1024
    assert sha256(data).hexdigest() == descriptor["sha256"]
    combined.update(data)
assert combined.hexdigest() == manifest["source"]["sha256"]
with tarfile.open(ROOT/manifest["source"]["name"],"r:gz") as sources:
    names = set(sources.getnames())
assert not any(n.endswith(".olean") for n in names)
assert all(n in names for n in receipt["files"] if n.endswith(".lean"))
for group in [*receipt["groups"], receipt["root"]]:
    assert {group+".lean", group+".command", group+".log"} <= names
summary = dict(original_run=run,original_artifact=identifier,raw_bytes=metadata["size_in_bytes"],
               original_ordinary_kernel_root=receipt["root"],checked_groups=len(receipt["groups"]),
               sources_sha256=combined.hexdigest(),source_bytes=manifest["source"]["bytes"],
               chunks=len(manifest["chunks"]),exit_status=0)
print(json.dumps(summary),flush=True)
