"""Audit original open upstream pull requests against one canonical tree and the signed queue."""
import datetime
import json
import os
from pathlib import Path
import subprocess
import urllib.error
import urllib.parse
import urllib.request

OWNER = "tharunekam"
PROJECT = "lefttosolve2/open-math-agents"
output = Path("official-audit")
output.mkdir(exist_ok=True)

def request(url, github=False):
    headers = {"User-Agent": "math-work-upstream-proof-audit/1"}
    if github:
        headers["Accept"] = "application/vnd.github+json"
        headers["Authorization"] = "Bearer " + os.environ["GH_TOKEN"]
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=90) as res:
        return json.load(res)

def github(route):
    return request("https://api.github.com/" + route, github=True)

def git(*args):
    return subprocess.check_output(["git","-C","canonical",*args]).decode().strip()

def fork_paths(candidates):
    query = urllib.parse.urlencode({
        "q": "is:pr is:open author:" + OWNER + " repo:" + PROJECT, "per_page": 100})
    found = github("search/issues?" + query)
    assert len(found["items"]) == found["total_count"]
    entries = [p for p in found["items"] if p["title"].lower().startswith("[batch]")]
    for p in entries:
        number = p["number"]
        previous = candidates.get(str(number))
        detail = github("repos/" + PROJECT + "/pulls/" + str(number))
        if detail["state"] != "open":
            continue
        assert detail["user"]["login"].lower() == OWNER
        assert detail["base"]["ref"] == "main"
        files = []
        for page in range(1, 2 + detail["changed_files"] // 100):
            result = github("repos/" + PROJECT + "/pulls/" + str(number) +
                            "/files?per_page=100&page=" + str(page))
            files.extend({k: f[k] for k in ("filename","sha","status")} for f in result)
        assert len(files) == detail["changed_files"] == len({f["filename"] for f in files})
        assert all(f["status"] != "renamed" for f in files), (number, files)
        changed = previous != detail["head"]["sha"] if previous else None
        yield {"number": number,"url":detail["html_url"],"head":detail["head"]["sha"],
               "branch":detail["head"]["ref"],"head_changed_since_inventory":changed,
               "checks_note":"A skipped GitHub check alone is insufficient for proof acceptance.",
               "files":files}

def signed_lookup(paths):
    earliest = {}
    rows = []
    for start in range(0, len(paths), 20):
        page = paths[start:start+20]
        q = urllib.parse.urlencode({"view":"earliest","paths":",".join(page)})
        reply = request("https://www.lefttosolve.com/api/queue?" + q)
        hits = reply["earliest"]
        assert isinstance(hits,dict) and set(hits) <= set(page)
        rows.append(reply)
        earliest.update(hits)
    return earliest, rows

snapshot = Path("inventory") / "research/math-fleet/workers/w9061618/publication/registry-audit/open-own-pr-heads.json"
expected = json.loads(snapshot.read_bytes())
prs = list(fork_paths(expected))
main = git("rev-parse","HEAD")
all_paths = sorted({f["filename"] for p in prs for f in p["files"]})
incumbents = {}
for i in range(0,len(all_paths),35):
    tree = git("ls-tree","-r",main,"--",*all_paths[i:i+35])
    incumbents.update({l.split("\t",1)[1]:l.split()[2] for l in tree.splitlines()})
proof_paths = [path for path in all_paths if path.startswith(("proofs/","reductions/"))]
signed, packets = signed_lookup(proof_paths)
(output/"first-party.json").write_text(json.dumps(packets,indent=2)+"\n")
counts = {}
for p in prs:
    summary = {}
    for f in p["files"]:
        path = f["filename"]
        current = incumbents.get(path)
        f.update(canonical_blob=current,earliest_signed=signed.get(path))
        state = ("deleted_on_main" if f["status"]=="removed" and current is None else
                 "exact_canonical_blob" if current == f["sha"] and f["status"]!="removed" else
                 "different_canonical_blob" if current is not None else "absent_from_main")
        f["canonical_state"] = state
        summary[state] = summary.get(state,0)+1
        counts[state] = counts.get(state,0)+1
    p["counts"] = summary
    p["all_changes_on_main"] = all(f["canonical_state"] in
                                      ("deleted_on_main","exact_canonical_blob") for f in p["files"])
    print("UPSTREAM_PR_AUDIT",p["number"],p["head"],p["all_changes_on_main"],json.dumps(summary),flush=True)
summary = {"canonical":main,"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "open_batch_prs":len(prs),"distinct_paths":len(all_paths),"originally_observed":len(expected),
           "signed_path_count":len(signed),"file_counts":counts,
           "all_changes_on_main":[p["number"] for p in prs if p["all_changes_on_main"]]}
(output/"open-upstream.json").write_text(json.dumps({"summary":summary,"pulls":prs},indent=2)+"\n")
print("OPEN_UPSTREAM_SUMMARY",json.dumps(summary,separators=(",",":")),flush=True)
