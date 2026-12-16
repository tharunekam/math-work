from pathlib import Path
import hashlib, json, subprocess
def git(*args):
    return subprocess.check_output(["git", "-C", "canonical", *args])
def read(p):
    return json.loads(Path("registry/verification/oma-publication", p).read_bytes())
ready = read("ready.json")["files"]
signed = {r["path"]:r["seq"] for r in read("reconciliations/2026-12-08/55-exact-signed.json")["entries"]}
for r in read("signed-receipts-65009-65011.json")["files"]:
    signed[r["path"]] = r.get("seq")
previous = {r["path"]:r["canonical"] for r in read("reconciliations/2026-12-08/145-paths.json")["rows"]}
rows = {r["path"]: r for r in ready}
assert len(rows) == 157 and len(signed) >= 55
prefixes = sorted({p.split("/")[0] for p in rows})
tree = {}
for folder in prefixes:
    for record in git("ls-tree", "-z", "HEAD:"+folder).split(b"\0"):
        if record:
            meta, name = record.split(b"\t",1)
            tree[folder+"/"+name.decode()] = meta.split()[2].decode()
results = []
for path,r in sorted(rows.items()):
    actual = tree.get(path)
    state = "same" if actual == r["blob"] else "absent" if actual is None else "different"
    item = dict(path=path, archive=r["blob"], canonical=actual, comparison=state, earlier_canonical=previous.get(path), first_party_seq=signed.get(path))
    if state == "same":
        data = git("cat-file", "blob", actual)
        assert hashlib.sha256(data).hexdigest()==r["sha256"]
        item["sha256"] = r["sha256"]
    results.append(item)
counts = {k:sum(r["comparison"]==k for r in results) for k in ("same","different","absent")}
changed = [r for r in results if r["path"] in previous and r["canonical"] != r["earlier_canonical"]]
report = dict(canonical=git("rev-parse","HEAD").decode().strip(),registry="81806204fce5a82d2ca038df647e07879a9d703e", counts=counts, changes_since_previous=changed, entries=results)
Path("canonical-comparison.json").write_text(json.dumps(report,indent=2)+"\n")
print("CHECKED_CANONICAL "+json.dumps({k:report[k] for k in ("canonical","registry","counts","changes_since_previous")}))
for r in results:
    if r["comparison"]=="same": print("EXACT_CANONICAL",json.dumps(r))
