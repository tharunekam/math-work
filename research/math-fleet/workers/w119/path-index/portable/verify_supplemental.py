"""Validate the later immutable PR head, path/blob and bitset tables."""
import hashlib
import json
import lzma
from pathlib import Path
import re
import sys

archive, receipt = map(Path, sys.argv[1:])
raw = archive.read_bytes()
expected = json.loads(receipt.read_text())
assert len(raw) == expected["bytes"]
assert hashlib.sha256(raw).hexdigest() == expected["sha256"]
data = json.loads(lzma.decompress(raw))
assert data["schema"] == 1
sha = re.compile(r"[0-9a-f]{40}").fullmatch
assert sha(data["baseline"])
heads = data["heads"]
assert len(heads) == expected["head_records"]
assert len({(str(row[0]), row[1]) for row in heads}) == len(heads)
for number, commit, proofs, reductions in heads:
    assert str(number).isdecimal() or number == "main"
    assert sha(commit) and all(v is None or sha(v) for v in (proofs,reductions))
controls = [row for row in heads if row[0] == "main"]
assert len(controls) == expected["baseline_controls"] == 1
assert controls[0][1] == data["baseline"]
assert len(heads)-len(controls) == expected["immutable_pr_records"]
assert len({str(q[0]) for q in heads if q[0] != "main"}) == expected["distinct_pr_numbers"]
patterns = [int(s,16) for s in data["patterns"]]
assert patterns == sorted(set(patterns))
assert len(patterns) == expected["patterns"]
assert all(0 < mask.bit_length() <= len(heads) for mask in patterns)
pairs = [(p,b) for p,b,_ in data["paths"]]
assert pairs == sorted(set(pairs)) and len(pairs) == expected["pairs"]
used = set()
for path, blob, group in data["paths"]:
    assert path.startswith(("proofs/","reductions/")) and path.endswith(".lean") and sha(blob)
    assert 0 <= group < len(patterns)
    used.add(group)
assert len(used) == len(patterns)
print(json.dumps(expected,sort_keys=True))
