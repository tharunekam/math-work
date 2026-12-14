import os
os.environ["GIT_NO_LAZY_FETCH"]="1"
__file__='/workspace/scratch/448e01ac7b0a/e107-026b/publication/root-r2/verify_fork_tree.py'
from pathlib import Path
import subprocess, json, hashlib
BASE = "f5696590b986f2ff6dedc72c8b3c08a62df20462"
FORK = "aa3bd4f4085cc9a9f50e91672a4357655a1dd5d2"
ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
REPO = ROOT / "e107-026b/upstream-current"
NAME = b"Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"
def git_hash(typ, data):
    return hashlib.sha1(typ.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()
def read_tree(spec):
    return subprocess.check_output(["git", "-C", str(REPO), "cat-file", "tree", spec])
def parse(data):
    entries, pos = [], 0
    while pos < len(data):
        space, nul = data.index(b" ", pos), data.index(b"\0", pos)
        entries.append((data[pos:space], data[space+1:nul], data[nul+1:nul+21]))
        pos = nul+21
    assert pos == len(data)
    return entries
def serialize(entries):
    entries = sorted(entries, key=lambda x: x[1] + (b"/" if x[0] in (b"40000", b"040000") else b""))
    return b"".join(mode+b" "+name+b"\0"+sha for mode,name,sha in entries)
src = (ROOT/"e107-026b/official-stock-review/candidate-Root.lean").read_bytes()
assert len(src) == 322143
assert hashlib.sha256(src).hexdigest() == "e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2"
blob = git_hash("blob", src)
assert blob == "6fb29295a576e9150d58b399930e0c6f0d6d208c"
commit = json.loads((HERE/"fork-commit-readback.json").read_text())
actual = json.loads((HERE/"fork-tree-readback.json").read_text())
assert commit["sha"] == FORK
assert [p["sha"] for p in commit["parents"]] == [BASE]
assert commit["tree"]["sha"] == actual["sha"]
assert actual["truncated"] is False
oldred = read_tree(BASE+":reductions")
red = parse(oldred)
assert NAME not in [name for _,name,_ in red]
newred = serialize(red + [(b"100644", NAME, bytes.fromhex(blob))])
redsha = git_hash("tree", newred)
assert redsha == next(e["sha"] for e in actual["tree"] if e["path"] == "reductions")
oldroot = read_tree(BASE+"^{tree}")
root = parse(oldroot)
assert sum(name == b"reductions" for _,name,_ in root) == 1
newroot = serialize([(mode,name,bytes.fromhex(redsha) if name == b"reductions" else sha) for mode,name,sha in root])
rootsha = git_hash("tree", newroot)
assert rootsha == actual["sha"]
assert len(root) == len(actual["tree"])
for mode,name,sha in root:
    observed = next(e for e in actual["tree"] if e["path"].encode() == name)
    assert observed["sha"] == (redsha if name == b"reductions" else sha.hex())
report = {
 "schema":"e107-clean-fork-exact-tree-v1",
 "session_id":"sess-20261214-0607-026b",
 "fork_commit":FORK,"parent":BASE,
 "base_tree":git_hash("tree",oldroot),
 "base_reductions_tree":git_hash("tree",oldred),
 "actual_api_fork_tree":rootsha,
 "actual_api_fork_reductions_tree":redsha,
 "exact_tree_reconstruction_matches":True,
 "only_changed_path":"reductions/"+NAME.decode(),"change":"add","mode":"100644",
 "source_bytes":len(src),"source_sha256":hashlib.sha256(src).hexdigest(),"source_git_blob":blob,
 "parent_metadata_source":"saved actual GitHub GET /git/commits/"+FORK,
 "method":"Reconstruct the exact raw Git reductions and root tree from the native base, adding only the verified candidate blob; compare both computed identities with the actual GitHub tree readback. No source or policy changes.",
 "checker_run":"PENDING"
}
(ROOT/"e107-026b/contract-review/fork-tree-independent/reconstruction.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))

