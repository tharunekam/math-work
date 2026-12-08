"""Offline structural replay of the exact W390 one-target census, not live PR reads.
Usage: python3 replay.py seed.zip final.zip
"""
import zipfile, gzip, json, collections, hashlib, sys
from pathlib import Path
seed_path, final_path = map(Path, sys.argv[1:])
assert hashlib.sha256(seed_path.read_bytes()).hexdigest() == "850dbfb13d8ad9e79ec2afa80b4063dbe490f06cab3aeb23e53e0eaacebe1f46"
assert hashlib.sha256(final_path.read_bytes()).hexdigest() == "7272abe48060d4dc48add0dc6a86db063c0c9578db3d15e1376a93394329c8a6"
seed, final = zipfile.ZipFile(seed_path), zipfile.ZipFile(final_path)
assert seed.testzip() is None and final.testzip() is None
meta = json.loads(final.read("seed.json"))
summary = json.loads(final.read("summary.json"))
assert json.loads(seed.read("controls.json")) == meta["controls"]
prog = [json.loads(x) for x in seed.read("progress.jsonl").splitlines()]
assert prog[-1] == meta["last_complete_page"]
sr = [json.loads(x) for x in gzip.decompress(seed.read("partial-heads.jsonl.gz")).splitlines()]
cache, keys, heads = {}, set(), set()
hits, unresolved, conflicts = [], [], []
checked = collections.Counter()
def add(r):
    assert len(r) == 7
    keys.add(tuple(r[:4]))
    heads.add(r[3])
    h, v = r[3], r[6]
    if h in cache and cache[h] != v:
        conflicts.append(h)
    cache[h] = v
    if v is not None:
        hits.append(r)
for r in sr:
    add(r)
assert len(sr) == meta["stored_rows"] == 45000
assert len(keys) == meta["distinct_versions"]
assert len(heads) == meta["distinct_heads"]
prev = {"stage": "open_suffix", "cursor": prog[-1]["next"]["endCursor"], "page": 0, "since": meta["controls"]["started_utc"], "update_floor": None}
transitions = 0
assert len(final.namelist()) == summary["journal_pages"] + 2
for i in range(1, summary["journal_pages"] + 1):
    p = json.loads(final.read(f"pages/{i:06}.json"))
    assert p["from"] == prev, i
    prev = p["next"]
    checked[p["from"]["stage"]] += len(p["checked"])
    unresolved.extend(p["unresolved"])
    for r in p["checked"]:
        add(r)
    if p.get("fresh_restore"):
        transitions += 1
assert prev == summary["stage"] and prev["stage"] == "complete"
assert dict(checked) == summary["checked_per_phase"]
assert len(keys) == summary["distinct_cached_versions"]
assert not hits and not unresolved and not conflicts
print(json.dumps({"seed_rows": len(sr), "journal_pages": summary["journal_pages"], "checked_per_phase": dict(checked), "journal_checked_rows": sum(checked.values()), "distinct_versions": len(keys), "distinct_heads": len(heads), "hits": len(hits), "unresolved": len(unresolved), "inconsistent_heads": len(conflicts), "restore_transitions": transitions}, sort_keys=True))
