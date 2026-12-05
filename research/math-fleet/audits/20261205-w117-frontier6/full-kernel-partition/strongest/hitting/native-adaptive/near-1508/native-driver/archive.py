"""Download only the eight shard artifacts from this run and commit its verified result."""
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import zipfile

REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/aux-w117-frontier6"
DEST = Path("research/math-fleet/audits/20261205-w117-frontier6/full-kernel-partition/strongest/hitting/native-adaptive/near-1508/native-result")

def command(*args, cwd=None, check=True):
    return subprocess.run(args, cwd=cwd, check=check, capture_output=True)

def hashes(b):
    return hashlib.sha256(b).hexdigest()

def download(base, run, head):
    listing = json.loads(command("gh","api",f"repos/{REPOSITORY}/actions/runs/{run}/artifacts?per_page=100").stdout)
    by_name = {a["name"]:a for a in listing["artifacts"]}
    receipts=[]
    for i in range(8):
        name = f"W117-source1508-split-{i}"
        art = by_name[name]
        assert not art["expired"]
        uri = f"repos/{REPOSITORY}/actions/artifacts/"+str(art["id"])
        official = json.loads(command("gh","api",uri).stdout)
        assert official["workflow_run"]["id"] == run and official["workflow_run"]["head_sha"] == head
        raw = command("gh","api",uri+"/zip").stdout
        assert len(raw) == art["size_in_bytes"] == official["size_in_bytes"]
        assert "sha256:"+hashes(raw) == art["digest"] == official["digest"]
        target = base/f"part-{i}"
        target.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            for member in z.infolist():
                n = member.filename
                if member.is_dir(): continue
                if Path(n).name != n or not (n=="shard.json" or n.endswith(".u16.gz")):
                    raise ValueError("unexpected shard member "+n)
                (target/n).write_bytes(z.read(member))
        doc = json.loads((target/"shard.json").read_bytes())
        assert doc["index"] == i and doc["count"] == 8
        receipts.append(dict(index=i,asset_id=art["id"],digest=art["digest"],
                             size=len(raw),source_records=len(doc["records"]),words=doc["words"]))
    (base/"shards.json").write_text(json.dumps(receipts,indent=2)+"\n")

def publish(repo, output):
    source_run = os.environ["GITHUB_RUN_ID"]
    dst = DEST / source_run
    for attempt in range(8):
        command("git","fetch","--quiet","origin","refs/heads/"+BRANCH,cwd=repo)
        command("git","switch","--detach","FETCH_HEAD",cwd=repo)
        result_dir=repo/dst
        for path in sorted(output.rglob("*")):
            if not path.is_file(): continue
            dstpath=result_dir/path.relative_to(output)
            dstpath.parent.mkdir(parents=True,exist_ok=True)
            if dstpath.exists():
                if hashes(dstpath.read_bytes()) != hashes(path.read_bytes()): raise RuntimeError("conflicting existing result "+str(dstpath))
            else: shutil.copyfile(path,dstpath)
        command("git","add","--sparse","--",str(dst),cwd=repo)
        if command("git","diff","--cached","--quiet",cwd=repo,check=False).returncode == 0:
            print("Verified source result already durable",flush=True)
            return
        doc=json.loads((output/"final.json").read_bytes())
        message=("W117 independently replay complete original canonical guard 1508" if doc["complete"] else
                 "W117 preserve every proved node and exact remaining original case1508 subguards")
        command("git","-c","user.name=W117 source archive","-c",
                "user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-m",message,cwd=repo)
        p=command("git","push","origin","HEAD:refs/heads/"+BRANCH,cwd=repo,check=False)
        if p.returncode==0:
            print(command("git","rev-parse","HEAD",cwd=repo).stdout.decode().strip(),flush=True)
            return
        if not any(x in p.stderr for x in [b'non-fast-forward',b'fetch first',b'stale info']):
            raise RuntimeError(p.stderr.decode())
        time.sleep(4)
    raise RuntimeError("continuous advancement of the auxiliary research branch")

if __name__=="__main__":
    if sys.argv[1]=="download":
        download(Path(sys.argv[2]),int(os.environ["GITHUB_RUN_ID"]),os.environ["GITHUB_SHA"])
    elif sys.argv[1]=="publish":
        publish(Path(sys.argv[2]).resolve(),Path(sys.argv[3]).resolve())
    else:
        raise ValueError("unknown mode")
