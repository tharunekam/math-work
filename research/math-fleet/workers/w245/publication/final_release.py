"""Read all changed PR heads since the original W245 clearance and all live fork tips."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from datetime import datetime, timezone
import json
import subprocess

root = Path("census/research/math-fleet/workers/w840/priority")
spec = spec_from_file_location("paths", root / "all-current-paths-delta.py")
paths = module_from_spec(spec)
spec.loader.exec_module(paths)
scan = paths.import_scan(root / "erdos601-upstream.py")
defs = json.loads((root / "finite-current-targets.json").read_bytes())
watched = set(defs["W245-existing-intake-335"]["exact"])
w116 = set(defs["W116-existing-signed-publisher"]["exact"])
cutoff = "2026-12-05T18:18:00Z"
upstream = "lefttosolve2/open-math-agents"
fork = "tharunekam/open-math-agents"
anchor = scan.now()
rows, pages = paths.updated(scan, cutoff)
named = {str(n): row["headRefOid"] for n, row in rows.items()}
first = paths.physical(scan, upstream, named)
refs = subprocess.check_output(["git", "ls-remote", "--heads", "https://github.com/" + fork + ".git"], text=True)
heads = {name.removeprefix("refs/heads/"): oid for oid, name in [s.split() for s in refs.splitlines()]}
fork_result = paths.physical(scan, fork, heads)
scan.REPO = upstream
after, pages2 = paths.updated(scan, anchor)
more = {str(n): row["headRefOid"] for n,row in after.items() if named.get(str(n)) != row["headRefOid"]}
last = paths.physical(scan, upstream, more)
assert all(item["all_objects_verified"] for item in (first, fork_result, last))
def summarize(item):
    return {**{key:value for key,value in item.items() if key != "matches"},
            "w245": [m for m in item["matches"] if m["path"] in watched],
            "w116": [m for m in item["matches"] if m["path"] in w116]}
report = {"baseline": 47542558178,"cutoff":cutoff,"started":anchor,"finished":scan.now(),
          "first_pages":pages,"final_pages":pages2,"all_updated":summarize(first),
          "all_forks":summarize(fork_result),"final_updated":summarize(last)}
scan.save("w245-final-release.json",report)
scan.save("w245-full-roster.json",{"initial":rows,"final":after,"fork":heads})
print("W245_RELEASE_CENSUS",json.dumps(report),flush=True)
