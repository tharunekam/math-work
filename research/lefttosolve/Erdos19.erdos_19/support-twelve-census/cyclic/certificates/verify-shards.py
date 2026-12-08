"""Read and independently replay the compact published cyclic coloring certificates."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json

folder = Path(__file__).resolve().parent
perms = json.loads((folder / "permutations.json").read_text())
ordinary_pairs = [(i,j,(1<<i)|(1<<j)) for i,j in combinations(range(13),2)]
assert len(perms)==20 and all(sorted(p)==list(range(13)) for p in perms)
counts = Counter()
seen = set()
total = 0
witness_digest = sha256()
for page in sorted(folder.glob("witness-*.jsonl")):
    for entry in page.read_text().splitlines():
        masks, choice, digits = json.loads(entry)
        assert 0 <= choice < len(perms) and len(digits) == len(masks)
        row = tuple(masks)
        assert row not in seen
        seen.add(row)
        occupied = [0]*13
        covered=set()
        for mask,digit in zip(masks,digits):
            assert 0 < mask < 4096 and 3 <= mask.bit_count() <=5
            color=int(digit,16)
            assert 0<=color<13 and mask & occupied[color]==0
            occupied[color] |= mask
            for i,j in combinations([i for i in range(12) if mask>>i&1],2):
                assert (i,j) not in covered
                covered.add((i,j))
        assert len(set.union(*({i for i in range(12) if m>>i&1} for m in masks)))==12
        for i,j,mask in ordinary_pairs:
            if (i,j) in covered: continue
            color=(perms[choice][i]+perms[choice][j])%13
            assert mask&occupied[color]==0
            occupied[color] |= mask
        counts[len(row)] += 1
        total += len(row) + 78 - len(covered)
        witness_digest.update(bytes([choice+1,*[int(c,16) for c in digits]]))
assert counts=={6:1,7:48,8:367,9:620,10:5401,11:2494}
receipt=json.loads((folder/'target-replay.json').read_text())
assert receipt['linesChecked']==total==496692
assert witness_digest.hexdigest()==receipt['compactWitnessSHA256']
print(f"{len(seen)} geometries, {total} line colors, {len(perms)} permutations")
