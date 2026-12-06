"""Reconcile the verified W245 submission with every updated PR and all current fork tips."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import subprocess

root = Path("census/research/math-fleet/workers/w840/priority")
spec = spec_from_file_location("paths", root / "all-current-paths-delta.py")
paths = module_from_spec(spec)
spec.loader.exec_module(paths)
scan = paths.import_scan(root / "erdos601-upstream.py")
defs = json.loads((root / "finite-current-targets.json").read_bytes())
watched = set(defs["W245-existing-intake-335"]["exact"])
cutoff = "2026-12-06T01:30:11Z"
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
            "w245": [m for m in item["matches"] if m["path"] in watched]}
report = {"baseline": 47584575567,"cutoff":cutoff,"started":anchor,"finished":scan.now(),
          "first_pages":pages,"final_pages":pages2,"all_updated":summarize(first),
          "all_forks":summarize(fork_result),"final_updated":summarize(last)}

# Identify only the expected fork branch as our staged contribution.
own = "batch/w245-erdos107-seven-sign-66dd1608"
oid = "0cfe6a06381c2792bc99c03136fde984c56ae2f6"
expected = {
    "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.lean": "853f96791c3d06a715d4456c0db706459cf23425",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H1.lean": "6cb8412f7e8a293bc9b7bd3d932c7866916ced8f",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H2.lean": "ff87cd95a80cd453968c3e5ab6040a20422c85ef",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H3.lean": "ab2c32d542a6cc089200781ed5327552e2b9cb7a",
    "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H4.R1.H2.R1.H4.lean": "cf0c79ebfbb3af5ab898740ab4226127a07c8d48"
}
fork_matches = report["all_forks"]["w245"]
our_matches = [r for r in fork_matches if r["name"] == own]
assert heads.get(own) == oid and all(r["head"] == oid for r in our_matches)
assert {r["path"]:r["blob"] for r in our_matches} == expected
report["other_fork_matches"] = [r for r in fork_matches if r["name"] != own]
report["prior_upstream_matches"] = report["all_updated"]["w245"] + report["final_updated"]["w245"]
report["exact_paths_clear"] = not (report["prior_upstream_matches"] or report["other_fork_matches"])
scan.save("w245-final-release.json",report)
scan.save("w245-full-roster.json",{"initial":rows,"final":after,"fork":heads})
print("W245_RELEASE_CENSUS",json.dumps(report),flush=True)
