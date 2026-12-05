"""Replay the current candidate's exact source content with all fourteen numerical audits."""
from hashlib import sha256
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys

d = Path(__file__).resolve().parent
fc = d.parents[2]
g = ["git", "-C", str(fc / "worker-git")]
rev = "e2dcd82471ade6ec541b0703cb95e5e9989c5707"
root = Path("research/math-fleet/workers/w51/runs")
sources = root / "w51-rule30-20261205t0202z/lean"
old = root / "w51-rule30-20261204t2218z/lean"
ops = root / "w51-rule30-20261205t0806z"

def js(x):
    return json.dumps(x, indent=2, ensure_ascii=False) + "\n"

updates = json.loads((d / "canonical-updates.json").read_text())
def put(path, contents):
    updates[str(path)] = contents

file = "Rule30WesternReturnTime.lean"
put(sources / file, (d / file).read_text())
for name in ["audit_western_return_time.py", "verification/western-return-time-receipt.json"]:
    put(ops / name, (d / Path(name).name).read_text())
manifest = sources / "declarations.json"
declarations = json.loads(updates[str(manifest)])
declarations["Rule30WesternReturnTime"] = ["W51.WesternReturnTime." + name for name in
    ["bounded_return", "cutoff_test", "bounded_prefix", "exact_after"]]
assert len(set(x for xs in declarations.values() for x in xs)) == 321
put(manifest, js(declarations))
replay = ops / "replay_numerical_audits.py"
anchor = '        "western_cutoffs": "western-cutoffs-receipt",'
assert updates[str(replay)].count(anchor) == 1
put(replay, updates[str(replay)].replace(anchor, anchor +
    '\n        "western_return_time": "western-return-time-receipt",'))

listed = subprocess.check_output([*g, "ls-tree", "-r", rev, str(root)], text=True)
blobs = {}
for row in listed.splitlines():
    meta, path = row.split("\t", 1)
    p = Path(path)
    if (p.parent in (sources, old) and p.suffix == ".lean" or p == replay
            or p.parent == ops and p.name.startswith("audit_")
            or p.parent == ops / "verification" and p.suffix == ".json"):
        blobs[path] = meta.split()[2]
fds = []
with TemporaryDirectory(dir=fc) as tmp:
    work = Path(tmp)
    for name in sorted(blobs.keys() | updates.keys()):
        path = work / name
        path.parent.mkdir(parents=True, exist_ok=True)
        content = updates[name].encode() if name in updates else subprocess.check_output(
            [*g, "cat-file", "blob", blobs[name]])
        if path.suffix == ".lean":
            fd = os.memfd_create(path.name)
            fds.append(fd)
            os.write(fd, content)
            os.symlink(f"/proc/{os.getpid()}/fd/{fd}", path)
        else:
            path.write_bytes(content)
    verified = json.loads(subprocess.check_output([sys.executable, str(work / replay)]))
assert verified["scanned_sources"] == 77 and len(verified["matched_receipts"]) == 14
report = {"base_commit":rev, "source_files":77, "manifest_declarations":321,
    "total_target_declarations":337, "canonical_changes":list(updates),
    "source_digests":{k:sha256(v.encode()).hexdigest() for k,v in updates.items()},
    "numerical_replay": verified, "kernel_checked":False}
(d / "return-integration.json").write_text(js(report))
print(js(report))
