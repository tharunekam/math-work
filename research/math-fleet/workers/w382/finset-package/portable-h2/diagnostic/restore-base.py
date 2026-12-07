"""Restore only same-compiler modules from the immutable six-rank base job."""
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import tarfile
from zipfile import ZipFile

repo = "tharunekam/math-work"
run_id = 47938546955
head = "62306ab839c01dd143fea5951f5da5a107e797b8"
source = "6157f306e65f55d47a6669c2e1a2c8bc52f96b2f"
name = f"h2-shared-{run_id}"
assert not Path("build").exists()
def api(endpoint):
    return subprocess.check_output(["gh", "api", f"repos/{repo}/actions/{endpoint}"])
def sha(data):
    return sha256(data).hexdigest()
meta = json.loads(api(f"runs/{run_id}"))
assert meta["head_sha"] == head and meta["path"] == ".github/workflows/w382-h2-rank-kernels.yml"
matches = [a for a in json.loads(api(f"runs/{run_id}/artifacts"))["artifacts"] if a["name"] == name and not a["expired"]]
assert len(matches) == 1, "Shared six-rank base has not produced its archive"
artifact = matches[0]
raw = api(f"artifacts/{artifact['id']}/zip")
assert len(raw) == artifact["size_in_bytes"] and "sha256:" + sha(raw) == artifact["digest"]
with ZipFile(BytesIO(raw)) as package:
    assert package.testzip() is None
    assert len(package.namelist()) == len(set(package.namelist()))
    data = package.read("shared.tgz")
    with tarfile.open(fileobj=BytesIO(data), mode="r:gz") as tar:
        for member in tar.getmembers():
            assert member.name == "build" or member.name.startswith("build/")
            assert ".." not in Path(member.name).parts and not (member.issym() or member.islnk())
        tar.extractall(filter="data")
    accepted = []
    for obj in sorted(Path("build").glob("*.olean")):
        ledger = [n for n in package.namelist() if n.rsplit("/", 1)[-1] == obj.stem + ".json"]
        assert len(ledger) == 1
        receipt = json.loads(package.read(ledger[0]))
        assert receipt["source_commit"] == source and receipt["workflow_commit"] == head
        assert str(receipt["run"]) == str(run_id) and receipt["status"] == "accepted"
        assert receipt["object_sha256"] == sha(obj.read_bytes())
        assert receipt["source_sha256"] == sha(obj.with_suffix(".lean").read_bytes())
        assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in receipt["compiler"]
        accepted.append(obj.stem)
assert "H2Right" in accepted, "The original generic right proof has not passed the kernel"
print(json.dumps({"run": run_id, "head": head, "source": source, "artifact": artifact["id"],
                  "sha256": sha(raw), "accepted": accepted}))
