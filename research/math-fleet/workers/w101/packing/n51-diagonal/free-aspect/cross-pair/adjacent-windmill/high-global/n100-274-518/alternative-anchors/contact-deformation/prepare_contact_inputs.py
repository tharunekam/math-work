"""Reconstruct the exact inputs for the fixed-size and free-size orientation searches."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument("directory", type=Path, help="directory containing the checked topology shards")
parser.add_argument("--git-dir", type=Path, help="math-work object database; defaults to current Git worktree")
parser.add_argument("--output", type=Path, default=Path("."))
args = parser.parse_args()
args.output.mkdir(parents=True, exist_ok=True)
git = ["git"]
if args.git_dir:
    git += ["--git-dir=" + str(args.git_dir)]

def blob(sha):
    b = subprocess.check_output(git + ["cat-file", "blob", sha])
    header = b"blob " + str(len(b)).encode() + bytes([0])
    assert hashlib.sha1(header + b).hexdigest() == sha
    return json.loads(b)

manifest = json.loads((args.directory/"frame-certificates-0000-1550.json").read_text())
boards = []
for name, source in sorted(manifest["archives"].items()):
    if name.startswith("contact-topologies-"):
        data = gzip.decompress((args.directory/name).read_bytes())
        assert hashlib.sha256(data).hexdigest() == source["sha256"]
        boards.extend(json.loads(data))
assert len(boards) == 4003
(args.output/"topology-representatives.json").write_text(json.dumps(boards, separators=(",",":"))+"\n")

book = {}
def add(k, hx):
    word = int(hx, 16)
    assert 0 < word and word.bit_length() < k
    book[k, word] = None

baseline = blob("53b3bf8cbc46d64f027a9fb176d1fb28b990c1e7")
for _, sha in baseline["metrics"]["ruleFiles"]:
    d = blob(sha)
    if "newOblongs" in d:
        for r in d["newOblongs"]:
            add(*r["record"][:2])
    else:
        for r in d["rows"]:
            add(*r[:2])
        if "newResta199Rule" in d:
            r = d["newResta199Rule"]
            add(r["parent"], r["mask"])
assert len(book) == 130935
rows = [[k,format(m,"x")] for k,m in sorted(book) if m.bit_length() <= 100]
assert len(rows) == 19173
b = (json.dumps(rows, separators=(",",":"))+"\n").encode()
(args.output/"old-rule-keys-through100.json.gz").write_bytes(gzip.compress(b, compresslevel=6, mtime=0))
print(json.dumps({"topologies":len(boards),"oldRules":len(book),"rawThrough100":len(rows)}))
