"""Compare exact prize proofs and direct registered reduction names across fork heads."""
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import tempfile
from pr_paths_fallback import Reader, commit_root, fetch, git, tree_entries

upstream = "https://github.com/lefttosolve2/open-math-agents.git"
fork = "https://github.com/tharunekam/open-math-agents.git"
targets = {target for row in json.loads(Path("prize-catalog-20261205.json").read_bytes()) for target in row["ids"]}
proofs = {(target + ".lean").encode() for target in targets}
reduce_name = re.compile(b"^(" + b"|".join(re.escape(t.encode()) for t in sorted(targets)) + rb")\.R[1-9][0-9]*\.lean$")
sha = re.compile("[0-9a-f]{40}")


def read_objects(reader, oid, kind):
    raw = reader.get(oid, kind)
    if hashlib.sha1(kind+b" "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != oid:
        raise ValueError("object mismatch")
    return raw


def parse_entries(raw):
    pos = 0
    while pos < len(raw):
        space = raw.index(b" ", pos)
        zero = raw.index(b"\0", space + 1)
        yield raw[space+1:zero], raw[zero+1:zero+21].hex()
        pos = zero+21


def advertised(url, pattern):
    lines = git(["ls-remote", "--refs", url, pattern]).decode().splitlines()
    result = {name:oid for oid,name in (line.split("\t") for line in lines)}
    if not result or not all(sha.fullmatch(oid) for oid in result.values()):
        raise ValueError("incomplete refs")
    return result


canonical = advertised(upstream, "refs/heads/main")["refs/heads/main"]
refs = advertised(fork, "refs/heads/*")
heads = sorted(set(refs.values()) | {canonical})
with tempfile.TemporaryDirectory(dir=".") as work:
    git(["init", "--bare", "--quiet"], cwd=work)
    git(["remote", "add", "origin", fork], cwd=work)
    fetch(work, heads, "blob:none")
    with Reader(work) as reader:
        roots = {tip:commit_root(reader,tip) for tip in heads}
    with Reader(work) as reader:
        directories = {root:tree_entries(reader,root,{b"proofs",b"reductions"}) for root in set(roots.values())}
    objects = {oid for dirs in directories.values() for mode,oid in dirs.values() if mode==b"40000"}
    cache = {}
    with Reader(work) as reader:
        for oid in objects:
            entries = parse_entries(read_objects(reader,oid,b"tree"))
            cache[oid] = {name.decode():blob for name,blob in entries if name in proofs or reduce_name.fullmatch(name)}

def observed(tip):
    result = {}
    for folder,(mode,oid) in directories[roots[tip]].items():
        if mode != b"40000":
            raise ValueError("Unexpected directory kind")
        for name,blob in cache[oid].items():
            if (folder==b"proofs" and name.encode() in proofs) or (folder==b"reductions" and reduce_name.fullmatch(name.encode())):
                result[folder.decode()+"/"+name] = blob
    return result


main_files = observed(canonical)
by_tip = []
for tip in sorted(set(refs.values())):
    files = observed(tip)
    by_tip.append({"head":tip,"refs":sorted(k for k,v in refs.items() if v==tip),
                   "exact_proofs":{p:s for p,s in files.items() if p.startswith("proofs/")},
                   "reductions_absent_or_different_on_canonical":{p:s for p,s in files.items()
                       if p.startswith("reductions/") and main_files.get(p)!=s}})
result = {"observed_at":dt.datetime.now(dt.timezone.utc).isoformat(),"canonical":canonical,
          "targets":sorted(targets),"canonical_paths":main_files,"fork_heads":by_tip,
          "notes":"Exact prize filenames and direct reduction names at every advertised submission-fork tip. A difference may reflect an older snapshot; PR changed paths and fleet ownership are checked separately."}
Path("all-prize-fork-paths.json").write_text(json.dumps(result,indent=2)+"\n")
print(len(targets),len(refs),len(set(refs.values())),len(main_files),sum(p.startswith("proofs/") for p in main_files))
