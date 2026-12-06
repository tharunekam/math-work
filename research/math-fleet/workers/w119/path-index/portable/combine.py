"""Merge digest-verified per-shard bitmaps and retain the exact PR number, commit and directory trees."""
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import lzma
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("manifest", type=Path)
parser.add_argument("shards", type=Path)
parser.add_argument("out", type=Path)
args = parser.parse_args()
manifest = json.loads(args.manifest.read_text())
items = manifest["shards"] if isinstance(manifest, dict) else manifest
heads, records, keys, offset = [], [], {}, 0
for item in items:
    with gzip.open(args.shards / (str(item["id"]) + ".json.gz")) as source:
        data = json.load(source)
    assert data["archive_sha256"] == item["sha256"]
    assert len(data["heads"]) == item["confirmed"]
    records.append({key: item[key] for key in ("id", "sha256", "bytes", "confirmed")})
    for number, commit, trees in data["heads"]:
        assert re.fullmatch(r"[0-9a-f]{40}", commit)
        heads.append([number, commit, trees.get("proofs"), trees.get("reductions")])
    for path, blob, hexmask in data["paths"]:
        bits = int(hexmask, 16)
        assert 0 < bits.bit_length() <= item["confirmed"]
        key = (path, blob)
        keys[key] = keys.get(key, 0) | (bits << offset)
    offset += item["confirmed"]

assert offset == 5983
patterns = sorted(set(keys.values()))
pattern_id = {bits: i for i, bits in enumerate(patterns)}
data = {
    "schema": 1,
    "source_archives": records,
    "head_columns": ["pr_number","commit","proofs_tree","reductions_tree"],
    "heads": heads,
    "patterns": [format(bits,"x") for bits in patterns],
    "paths": [[path,blob,pattern_id[bits]] for (path,blob),bits in sorted(keys.items())]
}
args.out.parent.mkdir(exist_ok=True, parents=True)
with lzma.open(args.out, "wt", encoding="utf-8", preset=3) as handle:
    json.dump(data,handle,separators=(",",":"))
with lzma.open(args.out) as handle:
    again = json.load(handle)
assert again == data
print(json.dumps({"confirmed_head_records":offset, "archive_count":len(records),
    "unique_path_blob_pairs":len(keys),"distinct_head_membership_patterns":len(patterns),
    "index_bytes":args.out.stat().st_size,"index_sha256":hashlib.sha256(args.out.read_bytes()).hexdigest()}))
