"""Resume an immutable census of open mathematical submissions on a bounded runner."""
import argparse
import base64
import hashlib
import json
import lzma
from pathlib import Path
import subprocess
import tempfile

from audit_open_batch_trees import main as inspect_upstream, write
from audit_coverage import build as summarize
from recover_pr_heads import main as inspect_forks

def sha(data):
    return hashlib.sha256(data).hexdigest()

def restore(code, work):
    with (code/"full-plan/open-batches-snapshot.tsv.xz.b64").open("rb") as f:
        census = lzma.decompress(base64.b64decode(f.read()))
    previous = code/"whole-open-batches"
    meta = json.loads((previous/"coverage.json").read_bytes())
    if sha(census) != meta["census_sha256"]:
        raise ValueError("different GitHub census")
    archive = (previous/"scanned-heads.jsonl.xz").read_bytes()
    if sha(archive) != meta["compressed_head_ledger_sha256"]:
        raise ValueError("damaged registered head ledger")
    contents = lzma.decompress(archive)
    if sha(contents) != meta["head_ledger_sha256"] or len(contents.splitlines()) != meta["total_verified_PR_heads"]:
        raise ValueError("incorrect existing source-tree receipts")
    work.mkdir(parents=True, exist_ok=True)
    source = work/"open-batches.tsv"
    source.write_bytes(census)
    data = work/"readback"
    data.mkdir(exist_ok=True)
    forks = {}
    with (data/"pr-heads.jsonl").open("w") as target:
        for line in contents.splitlines():
            row = json.loads(line)
            if "fork" in row:
                row["repository"] = row.pop("fork")
                forks[str(row["pr"])] = row
            else:
                print(json.dumps({**row,"census":meta["census_sha256"]}, separators=(",",":")), file=target)
    write(data/"recovered-heads.json", forks)
    write(data/"missing-refs.json", sorted(int(n) for n in forks))
    return source, data

def fork_metadata(ids, dest):
    known = {}
    for start in range(0, len(ids), 40):
        group = ids[start:start+40]
        fields = " ".join(f"p{n}:pullRequest(number:{n}){{number state changedFiles headRefName headRefOid headRepository{{nameWithOwner}}}}" for n in group)
        query = 'query{repository(owner:"lefttosolve2",name:"open-math-agents"){' + fields + '}}'
        call = subprocess.run(["gh","api","graphql","-f","query="+query],capture_output=True,text=True,timeout=90)
        if call.returncode:
            print("Fork metadata request unavailable; unresolved heads remain explicit.",flush=True)
            break
        doc = json.loads(call.stdout)
        if doc.get("errors"):
            break
        repo = doc["data"]["repository"]
        for n in group:
            PR=repo.get("p"+str(n))
            if not PR or PR["number"] != n or not PR.get("headRepository"):
                continue
            known[str(n)] = {"pr":n,"head":PR["headRefOid"],"repository":PR["headRepository"]["nameWithOwner"],
                             "ref":PR["headRefName"],"state":PR["state"].lower(),"changed_files":PR["changedFiles"]}
    write(dest, known)
    return known

def run(code, work, checkpoint_only):
    source, data = restore(code, work)
    out = work/"verified"
    if checkpoint_only:
        result = summarize(source,data,out)
    else:
        with tempfile.TemporaryDirectory() as scratch:
            try:
                inspect_upstream(source,Path(scratch),data,140)
                old = json.loads((data/"recovered-heads.json").read_bytes())
                missing = json.loads((data/"missing-refs.json").read_bytes())
                ids = sorted(set(missing)-{int(n) for n in old})
                # Use a bounded number of requests for unadvertised refs. A failed API lookup
                # leaves distinct missing heads in the report rather than inferring an empty tree.
                seed = data/"fork-metadata.json"
                meta = fork_metadata(ids,seed) if ids else {}
                if meta:
                    chosen = data/"forks-to-read.json"
                    write(chosen, [int(n) for n in meta])
                    inspect_forks(chosen,data/"recovered-heads.json",Path(scratch),seed)
            finally:
                result = summarize(source,data,out)
    print(json.dumps(result,sort_keys=True),flush=True)
    return result
if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("workspace",type=Path);p.add_argument("--checkpoint-only",action="store_true")
    args=p.parse_args()
    run(Path(__file__).resolve().parent,args.workspace,args.checkpoint_only)
