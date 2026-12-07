"""Inspect the current fork's exact original directories for the claimed Green leaf."""
from datetime import datetime, timezone
from pathlib import Path
import gzip
import hashlib
import json
import re
import subprocess
import tempfile


W = Path(__file__).resolve().parents[1]
REG = W.parent / "dec6-registry"
TARGET = "Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4"
PARTS = TARGET.split(".")
ANCESTORS = {
    "proofs/" + ".".join(PARTS[:k]) + ".lean"
    for k in range(2, len(PARTS) + 1)
    if k == 2 or PARTS[k - 1].startswith("H")
}
REMOTE = "https://github.com/tharunekam/open-math-agents.git"


def watched(path):
    return path in ANCESTORS or path.startswith(("proofs/" + TARGET + ".", "reductions/" + TARGET + "."))


def live():
    raw = subprocess.check_output(["git", "ls-remote", "--heads", REMOTE], timeout=90)
    return {name: head for head, name in (line.split() for line in raw.decode().splitlines())}


def lines(path):
    if not path.exists():
        return []
    return [json.loads(row) for row in path.read_text().splitlines() if row.endswith("}")]


known = {}
with gzip.open(REG / "green15-binary-index.jsonl.gz", "rt") as stream:
    for line in stream:
        oid, names = json.loads(line)
        known[oid] = list(names)
for name in ["small-family-dirs.jsonl", "green-filename-coverage.jsonl", "adjacent-source-directories.jsonl"]:
    for row in lines(W / "clearance-0143" / name):
        known[row["oid"]] = row["names"]
baseline_path = REG / "next-leaf-reads/fork-index.json.gz"
baseline = json.loads(gzip.decompress(baseline_path.read_bytes()))
folders = dict(baseline["head_folders"])
start = live()
new_heads = sorted(set(start.values()) - set(folders))
with tempfile.TemporaryDirectory(dir=W / "clearance-0143") as temporary:
    subprocess.run(["git", "init", "-q", "--bare", temporary], check=True)
    git = ["git", "--no-lazy-fetch", "-C", temporary, "-c", "fetch.negotiationAlgorithm=noop"]

    def fetch(oids, filter_name):
        if oids:
            subprocess.run(
                git + ["fetch", "-q", "--no-tags", "--no-auto-gc", "--no-write-fetch-head", "--depth=1", "--filter=" + filter_name, "--stdin", REMOTE],
                input=("\n".join(oids) + "\n").encode(), check=True, timeout=120,
            )

    def object_data(kind, oid):
        data = subprocess.check_output(git + ["cat-file", kind, oid])
        assert hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest() == oid
        return data

    for index in range(0, len(new_heads), 8):
        group = new_heads[index:index + 8]
        fetch(group, "tree:0")
        roots = {head: object_data("commit", head).splitlines()[0].split()[1].decode() for head in group}
        fetch(sorted(set(roots.values())), "blob:none")
        for head, root in roots.items():
            object_data("tree", root)
            rows = subprocess.check_output(git + ["ls-tree", "-z", root]).split(b"\0")
            folders[head] = {
                name.decode(): info.split()[2].decode()
                for info, name in (row.split(b"\t", 1) for row in rows if row)
                if name in (b"proofs", b"reductions")
            }
    required = {oid for head in start.values() for folder, oid in folders[head].items() if folder in ("proofs", "reductions")}
    missing = sorted(required - set(known))
    pattern = re.compile(rb"(?:100644|100755|120000|40000) (Green14\.W_3_15\.[^\0]*)\0")
    for index in range(0, len(missing), 4):
        group = missing[index:index + 4]
        fetch(group, "blob:none")
        for oid in group:
            raw = object_data("tree", oid)
            known[oid] = [match[1].decode() for match in pattern.finditer(raw)]
            with (W / "clearance-0143/adjacent-source-directories.jsonl").open("a") as stream:
                print(json.dumps({"oid": oid, "names": known[oid], "method": "original_fork_directory"}), file=stream)
        print("fork directories", min(index + 4, len(missing)), "/", len(missing), flush=True)
end = live()
matches = {
    ref: sorted(folder + "/" + name for folder, oid in folders[head].items() if folder in ("proofs", "reductions") for name in known[oid] if watched(folder + "/" + name))
    for ref, head in start.items()
}
record = {
    "checked_at": datetime.now(timezone.utc).isoformat(),
    "target": TARGET,
    "initial_refs": start,
    "final_refs": end,
    "checked_heads": len(set(start.values())),
    "checked_directories": len(required),
    "head_directories": {head: folders[head] for head in set(start.values())},
    "absent_directories": {head: sorted({"proofs", "reductions"} - set(folders[head])) for head in set(start.values()) if {"proofs", "reductions"} - set(folders[head])},
    "matches": {ref: names for ref, names in matches.items() if names},
    "moved_during_scan": {ref: head for ref, head in end.items() if start.get(ref) != head},
    "deleted_during_scan": sorted(set(start) - set(end)),
    "baseline_sha256": hashlib.sha256(baseline_path.read_bytes()).hexdigest(),
}
output = W / "publication/green-fork-current.json"
output.write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
print(record["checked_heads"], record["matches"], record["moved_during_scan"], flush=True)
