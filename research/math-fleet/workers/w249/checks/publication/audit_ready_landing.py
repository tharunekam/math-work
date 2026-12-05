"""Join the current authorized publication queue to canonical Git and both live filing ledgers."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen

queue, upstream, output = map(Path, sys.argv[1:4])
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

def site(route, params):
    req = Request("https://www.lefttosolve.com" + route + "?" + urlencode(params),
                  headers={"User-Agent": "OpenMathAgents-verified-intake-audit/1.0"})
    for attempt in range(4):
        try:
            with urlopen(req, timeout=40) as r:
                return json.load(r)
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)

manifest = json.loads((queue / "verification/oma-publication/ready.json").read_text())
holds = json.loads((queue / "verification/oma-publication/batch-holds.json").read_text())["files"]
rows = manifest["files"]
paths = [r["path"] for r in rows]
if len(paths) != len(set(paths)):
    raise ValueError("repeated ready path")
can = {}
for row in git(upstream, "ls-tree", "-r", "HEAD", "--", *paths).splitlines():
    info, path = row.split("\t", 1)
    can[path] = info.split()[2]
signed, pending = {}, {}
site_snapshots = set()
for start in range(0, len(paths), 8):
    subset = paths[start:start+8]
    params = {"view":"earliest","paths":",".join(subset)}
    response = site("/api/queue", params)
    if response.get("enabled") is not True or response.get("live") is not True:
        raise ValueError("signed ledger unavailable")
    signed.update(response["earliest"])
    for excluded in ("tharunekam", "julianibarz"):
        response = site("/api/pending", {**params, "by":excluded})
        if not response.get("asOf"):
            raise ValueError("pending-PR snapshot missing")
        site_snapshots.add(response["asOf"])
        for path, pr in response["earliest"].items():
            if path not in pending or int(pr["pr"]) < int(pending[path]["pr"]):
                pending[path] = pr
result = []
for row in rows:
    path, expected = row["path"], row["blob"]
    disk = queue / row["source"]
    if git(queue, "hash-object", str(disk.resolve())) != expected:
        raise ValueError("archived source differs at " + path)
    if hashlib.sha256(disk.read_bytes()).hexdigest() != row["sha256"]:
        raise ValueError("archived source digest differs at " + path)
    state = ("canonical_identical" if can.get(path) == expected else
             "canonical_other" if path in can else "signed" if path in signed else
             "open_pr" if path in pending else "earlier_batch_hold" if path in holds else
             "check_worker_and_publish")
    result.append({"path":path,"expected":expected,"canonical":can.get(path),"signed":signed.get(path),
                   "pending":pending.get(path),"held_prs":holds.get(path,[]),"state":state,
                   "worker":row.get("source_branch")})
report = {"at":datetime.now(timezone.utc).isoformat(),"canonical":git(upstream,"rev-parse","HEAD"),
          "publication_main":git(queue,"rev-parse","HEAD"), "signed_ledger_live":True,
          "pr_snapshots":sorted(site_snapshots),"counts":{s:sum(r["state"]==s for r in result)
            for s in sorted({r["state"] for r in result})},"files":result}
output.write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps({**{k:v for k,v in report.items() if k!="files"},
                  "investigate":[r for r in result if r["state"]=="check_worker_and_publish"]},indent=2))
