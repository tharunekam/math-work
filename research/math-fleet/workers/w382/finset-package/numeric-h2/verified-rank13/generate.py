"""Emit the rank-13 Entry DAG, verify its physical words, and retain the original H2 target."""
import hashlib
import json
import re
import sys
from collections import Counter
from pathlib import Path

source_path, destination, receipt = map(Path, sys.argv[1:])
raw = source_path.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "28dee78f9933f8f2ded86cff8c9164da240933a624010344389ad19d938db7c2"
s = raw.decode()
pages = s.split("private def pages : List (Nat × Nat × Nat) := [", 1)[1].split("private def bank", 1)[0]
nodes = [None, None]
for level, n, packed in re.findall(r"\((\d+),(\d+),0x([0-9a-f]+)\)", pages):
    code = int(packed, 16)
    for _ in range(int(n)):
        low, high = code & 65535, (code >> 16) & 65535
        assert low < len(nodes) and high < len(nodes)
        assert all(nodes[child] is None or nodes[child][0] < int(level) for child in (low, high))
        nodes.append((int(level), low, high))
        code >>= 32
    assert code == 0
assert len(nodes) == 22328

def reachable(root):
    seen, work = set(), [root]
    while work:
        i = work.pop()
        if i < 2 or i in seen:
            continue
        seen.add(i)
        work.extend(nodes[i][1:])
    return sorted(seen)

def words(i, high):
    if i == 0:
        return
    if i == 1:
        yield high
        return
    place, lo, hi = nodes[i]
    yield from words(lo, high)
    yield from words(hi, high | (1 << place))

def free(word):
    return not any(word & (word >> d) & (word >> (2*d)) & (word >> (3*d)) for d in range(1,8))

counts = Counter()
for w in range(1 << 23):
    k = w.bit_count()
    if 9 <= k <= 14 and free(w):
        counts[k] += 1

checked = {}
for rank in range(9,15):
    root = 22322 + rank - 9
    prev, count = -1, 0
    h = hashlib.sha256()
    for w in words(root,0):
        assert prev < w < 1 << 23 and w.bit_count() == rank and free(w)
        h.update(w.to_bytes(3, "little"))
        prev, count = w, count + 1
    assert count == counts[rank]
    checked[rank] = {"root": root, "reachable_nonterminal_nodes": len(reachable(root)),
                     "physical_words":count, "ascending_u24_le_sha256":h.hexdigest()}

rank, root = 13, 22326
def label(i):
    if i == 0:
        return "emptyEntry"
    if i == 1:
        return "zeroEntry"
    return "rank13Entry" if i == root else f"rank13Node{i}"

declarations = []
for i in reachable(root):
    n, low, high = nodes[i]
    declarations.append(f"private def {label(i)} : Entry := combine {n} {label(low)} {label(high)}")
text = "\n".join(declarations)
needle = "def entry (k : Nat) : Entry :=\n  if k = 14 then rank14Entry else bank[22322+(k-9)]?.getD emptyEntry"
assert s.count(needle) == 1
s = s.replace(needle, "/-- The complete rank-13 tail dictionary in dependency order. -/\n" + text +
              "\n\ndef entry (k : Nat) : Entry :=\n  if k = 14 then rank14Entry else if k = 13 then rank13Entry else bank[22322+(k-9)]?.getD emptyEntry")
old = "private theorem physical13 : (entry 13).truth = validMasks 23 13 := by decide +kernel"
assert s.count(old) == 1
s = s.replace(old, old.replace("by decide +kernel", "by\n  simp only [entry]\n  decide +kernel"))
raw_candidate = s.encode()
assert len(raw_candidate) < 512*1024
destination.parent.mkdir(parents=True,exist_ok=True)
destination.write_bytes(raw_candidate)
metadata = {"source_sha256":hashlib.sha256(raw).hexdigest(),
            "candidate_sha256":hashlib.sha256(raw_candidate).hexdigest(),
            "candidate_bytes":len(raw_candidate),
            "candidate_git_blob":hashlib.sha1(b"blob "+str(len(raw_candidate)).encode()+b"\0"+raw_candidate).hexdigest(),
            "geometry":{"points":23,"progression_length":4,"tested_physical_words":1<<23,
                        "rank_sets":checked},
            "rank13_evidence":"The sorted BDD word set is a subset of the geometric set and both cardinalities are 1186.",
            "kernel_status":"Pending for the rank-13 equality on the specialized Entry DAG."}
receipt.write_text(json.dumps(metadata,indent=2)+"\n")
print(json.dumps(metadata))
