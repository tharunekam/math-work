"""Verify the finite sliding-window statement on permutations with every next symbol."""
from argparse import ArgumentParser
from pathlib import Path
from hashlib import sha256
from itertools import permutations, product
import json

parser=ArgumentParser()
parser.add_argument("--verify",required=True,type=Path)
folder=parser.parse_args().verify
files=["W51PhaseForkIntervals.lean","W51PhaseForkSchedule.lean"]
sources={s:sha256((folder/s).read_bytes()).hexdigest() for s in files}
counts=[]
for p in range(1,9):
    blocks=extensions=0
    whole=(1<<p)-1
    for word in permutations(range(p)):
        blocks+=1
        mask=0
        for r in word[1:]: mask|=1<<r
        for r in range(-1,p):
            after=mask|(1<<r if r>=0 else 0)
            assert (after==whole)==(r==word[0])
            extensions+=1
    counts.append([p,blocks,extensions])
tested=surjective=0
for p in range(1,7):
    for word in product(range(-1,p),repeat=p):
        tested+=1
        if len({x for x in word if x>=0})==p:
            surjective+=1
            assert len(set(word))==p and -1 not in word
print(json.dumps({"source_sha256":sources,"permutation_extensions":counts,
    "all_partial_assignments_through_6":tested,"covering_assignments_through_6":surjective},sort_keys=True))
