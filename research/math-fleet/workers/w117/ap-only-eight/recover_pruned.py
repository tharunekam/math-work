"""Recover the exact original split assumptions at every subtree pruned using the 44 geometric clauses."""
from array import array
from pathlib import Path
import argparse
import gzip
import hashlib
import json
import sys

def recover(archive, receipt):
    raw = gzip.decompress(archive.read_bytes())
    assert hashlib.sha256(raw).hexdigest() == receipt["source_raw_sha256"]
    words = array("H")
    words.frombytes(raw)
    if sys.byteorder != "little":
        words.byteswap()
    start = array("i", (0 for _ in words))
    stack = []
    for i, word in enumerate(words):
        if word == 0:
            start[i] = i
        else:
            right = stack.pop()
            left = stack.pop()
            assert right == i-1 and left == start[right]-1
            start[i] = start[left]
        stack.append(i)
    assert stack == [len(words)-1]
    out = []
    for first, end in receipt["delta_ranges"]:
        target = end-1
        assert start[target] == first and words[target] > 0
        guard = list(receipt["signed_guard"])
        current = stack[0]
        while current != target:
            pivot = words[current]
            assert pivot > 0 and start[current] <= target < current
            right = current-1
            left = start[right]-1
            if target <= left:
                guard.append(pivot)
                current = left
            else:
                guard.append(-pivot)
                current = right
        out.append({"interval":[first,end],"original_pivot":words[target],"guard":guard})
    return out

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original",type=Path)
    parser.add_argument("receipts",type=Path)
    parser.add_argument("output",type=Path)
    a = parser.parse_args()
    result = []
    for p in sorted(a.receipts.glob("r*.json")):
        receipt = json.loads(p.read_bytes())
        if receipt["delta_ranges"]:
            result.extend(dict(tree=p.stem, **row) for row in recover(a.original/(p.stem+".ptree.gz"),receipt))
    a.output.write_text(json.dumps(result,separators=(",",":"))+"\n")
if __name__ == "__main__":
    main()
