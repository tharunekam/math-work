"""Restore an existing Git commit using its published base, exact source blobs and raw header."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

area = Path(__file__).resolve().parent
group = sys.argv[1]
data = json.loads((area / (group + ".json")).read_bytes())
body = (area / (group + ".commit")).read_bytes()
canonical = Path("canonical").resolve()
supplier = Path("candidate-input").resolve()
result = Path("result").resolve()
result.mkdir(exist_ok=True)

def git(directory, *args, data=None):
    return subprocess.check_output(["git","-C",str(directory),*args],input=data)

def sha(directory, *args, data=None):
    return git(directory,*args,data=data).decode().strip()

assert sha(canonical,"rev-parse","HEAD") == data["base"]
assert sha(supplier,"rev-parse","HEAD") == data["source_commit"]
assert not git(canonical,"status","--porcelain")
assert sha(canonical,"hash-object","-t","commit","--stdin",data=body) == data["commit"]
receipts = []
for item in data["paths"]:
    src, target, expected = item["source"],item["destination"],item["blob"]
    assert not git(canonical,"ls-tree","HEAD","--",target)
    raw = git(supplier,"show","HEAD:"+src)
    assert sha(canonical,"hash-object","--stdin",data=raw) == expected
    path = canonical / target
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(raw)
    assert sha(canonical,"hash-object",target) == expected
    git(canonical,"add","--sparse","--",target)
    receipts.append({"path":target,"git_blob":expected,"bytes":len(raw),"sha256":sha256(raw).hexdigest()})
root = sha(canonical,"write-tree")
assert root == data["expected_tree"], (root,data["expected_tree"])
commit = sha(canonical,"hash-object","-w","-t","commit","--stdin",data=body)
assert commit == data["commit"]
git(canonical,"update-ref","--no-deref","HEAD",commit,data["base"])
assert not git(canonical,"status","--porcelain")
assert sha(canonical,"rev-parse","HEAD^") == data["base"]
assert sha(canonical,"rev-parse","HEAD^{tree}") == data["expected_tree"]
changes = git(canonical,"diff","--no-renames","--name-status",data["base"],"HEAD").decode().splitlines()
assert sorted(changes) == sorted("A\t"+x["destination"] for x in data["paths"])
record = {**data,"verified_git_tree":root,"restored_sources":receipts,"diff":changes}
(result / "reconstructed-clean-fork.json").write_text(json.dumps(record,indent=2)+"\n")
print("RECONSTRUCTED_IDENTICAL_COMMIT",commit,root,flush=True)
for item in receipts:
    print("SOURCE",item["path"],item["git_blob"],item["bytes"],flush=True)
