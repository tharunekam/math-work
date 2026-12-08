"""Prepare the three exact files from the named public fork and validate its tree."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

MANIFEST=Path("research/research/math-fleet/workers/w852/publication/registered83-5382/sources.json")
root=Path("checker")
branch="batch/w852-erdos1052-three-divisor83-leaves"
canonical="b26a3f9b043269d5b9eebc1d391ddf11d50233d5"

def git(*args):
    return subprocess.check_output(["git","-C",str(root),*args])

def sha(data):
    return hashlib.sha256(data).hexdigest()

rows=json.loads(MANIFEST.read_bytes())["proofs"]
wanted={row["target"] for row in rows}
packet=Path(os.environ["PACKET"])
results=Path("results")
(packet/"proofs").mkdir(parents=True,exist_ok=True)
results.mkdir(exist_ok=True)
for attempt in range(13):
    if attempt:
        time.sleep(45)
        git("fetch","--no-tags","--depth=6","origin","refs/heads/"+branch)
        git("checkout","--detach","FETCH_HEAD")
    head=git("rev-parse","HEAD").decode().strip()
    diff=git("diff","--no-renames","--name-status",canonical,head).decode().splitlines()
    if set(diff)=={"A\t"+path for path in wanted}:
        break
else:
    raise RuntimeError("Named fork head has not reached the three expected additions")
git("merge-base","--is-ancestor",canonical,head)
request={"base":head,"canonical":canonical,"formal":"9097e2f90e66d2f6244209cb1c07f7120d17ec53","session":"w852-three-divisor83","proofs":{}}
for row in rows:
    source=git("show",head+":"+row["target"])
    assert sha(source)==row["sha256"]
    for rev in [canonical,head]:
        assert git("rev-parse",rev+":"+row["parent"]).decode().strip()==row["parent_git_blob"]
    (packet/row["target"]).write_bytes(source)
    request["proofs"][Path(row["target"]).name]=row["sha256"]
encoded=(json.dumps(request,indent=2)+"\n").encode()
(packet/"request.json").write_bytes(encoded)
(results/"request.json").write_bytes(encoded)
(results/"sources.json").write_bytes(MANIFEST.read_bytes())
(results/"git-diff.txt").write_text("\n".join(diff)+"\n")
(results/"named-tree.txt").write_bytes(git("rev-parse",head+"^{tree}"))
(results/"named-head.txt").write_text(head+"\n")
(results/"source-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
driver=Path("research/research/math-fleet/workers/w852/publication/registered83-5382/check_clean.py").read_bytes()
(packet/"check_batch.py").write_bytes(driver)
print(json.dumps({"canonical":canonical,"head":head,"branch":branch,"diff":diff}),flush=True)
