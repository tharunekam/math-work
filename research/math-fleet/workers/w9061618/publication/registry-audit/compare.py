import hashlib
import json
import os
import pathlib
import subprocess

def git(checkout, *args):
    return subprocess.check_output(["git", "-C", str(checkout), *args])

root = pathlib.Path.cwd()
registry = json.loads((root / "registry/verification/oma-publication/ready.json").read_bytes())
canonical = root / "canonical"
assert git(canonical, "rev-parse", "HEAD").decode().strip() == os.environ["CANONICAL"]
assert git(root / "registry", "rev-parse", "HEAD").decode().strip() == os.environ["REGISTRY"]
files = registry["files"]
assert len(files) == 155 and len({f["path"] for f in files}) == len(files)
paths = [f["path"] for f in files]
entries = git(canonical, "ls-tree", "-z", "HEAD", "--", *paths)
blobs = {}
for record in entries.split(b"\0"):
    if not record:
        continue
    header, name = record.split(b"\t", 1)
    mode, kind, sha = header.decode().split()
    assert mode == "100644" and kind == "blob"
    blobs[name.decode()] = sha
rows = []
for f in files:
    path, wanted = f["path"], f["blob"]
    actual = blobs.get(path)
    status = "ABSENT" if actual is None else ("SAME_GIT_BLOB" if actual == wanted else "OTHER_GIT_BLOB")
    rows.append({"path": path, "registry_blob": wanted, "canonical_blob": actual, "registry_sha256": f.get("sha256"), "status": status})
    print("REGISTRY_ROW " + json.dumps(rows[-1], ensure_ascii=False), flush=True)
out = {"canonical": os.environ["CANONICAL"], "registry_commit": os.environ["REGISTRY"], "registry_path": "verification/oma-publication/ready.json", "rows": rows}
out["counts"] = {s: sum(r["status"] == s for r in rows) for s in ["ABSENT","SAME_GIT_BLOB","OTHER_GIT_BLOB"]}
pathlib.Path("registry-canonical.json").write_text(json.dumps(out, indent=2) + "\n")
print("REGISTRY_COUNTS " + json.dumps(out["counts"]))
