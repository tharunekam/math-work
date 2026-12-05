"""Find complete positive reduction trees in canonical main for previous submissions."""
import base64
import collections
import functools
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

prior = json.loads(Path(sys.argv[1]).read_text())
root = Path(sys.argv[2])
out = Path(sys.argv[3])
def git(*args):
    return subprocess.check_output(["git", "-C", str(root), *args])

tree = git("ls-tree", "-r", "-z", "HEAD", "proofs", "reductions").decode().split(chr(0))
paths = {}
reductions = collections.defaultdict(list)
for entry in tree:
    if not entry:
        continue
    meta, path = entry.split(chr(9), 1)
    paths[path] = meta.split()[2]
    match = re.fullmatch(r"reductions/(.+)[.]R([1-9][0-9]?)[.]lean", path)
    if match:
        reductions[match[1]].append((int(match[2]), path))
def source(path):
    return git("show", "HEAD:" + path).decode()
def has_route(task):
    return "proofs/" + task + ".lean" in paths or bool(reductions.get(task))

@functools.lru_cache(None)
def check(task):
    path = "proofs/" + task + ".lean"
    if path in paths:
        src = source(path)
        positive = re.findall(r"(?m)^\s*theorem\s+OMA[.]solution\s*:\s*([^\n]+)", src)
        negative = re.findall(r"(?m)^\s*theorem\s+OMA[.]disproof\s*:", src)
        if len(positive) == 1 and not negative:
            return {"kind": "canonical_direct", "task": task, "path": path, "blob": paths[path], "declaration": positive[0][:600]}
    for _, path in sorted(reductions.get(task, [])):
        rid = Path(path).stem
        if not all(has_route(rid + ".H" + str(i)) for i in (1, 2)):
            continue
        src = source(path)
        steps = sorted(map(int, re.findall(r"(?m)^def\s+H([1-4])\s*:\s*Prop\s*:=", src)))
        if not (2 <= len(steps) <= 4 and steps == list(range(1, len(steps)+1))):
            continue
        main = re.search(r"(?ms)^theorem\s+main\b(.{1,3000}?)\s*:=",src)
        if not main or not all(re.search(r"\bH"+str(i)+r"\b",main[1]) for i in steps):
            continue
        children = [check(rid + ".H" + str(i)) for i in steps]
        if all(x for x in children):
            return {"kind": "canonical_reduction", "task": task, "reduction": path, "blob": paths[path],
                    "entry": " ".join(main[1].split()), "steps": children}
    return None

rows = []
for pr in prior["pull_requests"]:
    if pr["proposal"]:
        continue
    for file in pr["files"]:
        path = file["path"]
        if not path.startswith("proofs/") or not path.endswith(".lean"):
            continue
        task = Path(path).stem
        proof = check(task)
        rows.append({"pr":pr["number"],"proposed_path":path,"submitted_head":pr["head"],"canonical_path_blob":paths.get(path),
                     "complete_positive_tree":proof})
        if proof:
            print("Prior PR",pr["number"],"has complete canonical reduction tree for",task,flush=True)
report = {"base":git("rev-parse","HEAD").decode().strip(),"canonical_proofs_tree":git("rev-parse","HEAD:proofs").decode().strip(),
          "canonical_reductions_tree":git("rev-parse","HEAD:reductions").decode().strip(),"positive_roots":sum(bool(r["complete_positive_tree"]) for r in rows),
          "proof_paths":len(rows),"scope":"Constructive witness inventory for positive reductions. A null witness for a route does not establish openness.", "rows":rows}
raw = json.dumps(report,sort_keys=True,separators=(",",":")).encode()
out.write_bytes(raw)
print("W40_CLOSURE_COUNTS",report["positive_roots"],len(rows))
for i in range(0,len(raw),7500):
    print("W40_CLOSURE_%03d=" % (i//7500) + base64.b64encode(raw[i:i+7500]).decode())
print("W40_CLOSURE_SHA256=" + hashlib.sha256(raw).hexdigest())
if not any(r["pr"]==182070 and r["complete_positive_tree"] for r in rows):
    raise ValueError("independently verified Erdos 1 closure reference missing")
