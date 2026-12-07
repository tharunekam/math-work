"""List every marked pair in the full E485 catalogue having degrees 80, 82 and codegree seven."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
import sys
roster,dest=map(Path,sys.argv[1:3])
words=roster.read_text().splitlines()
assert len(words)==823 and sha256(roster.read_bytes()).hexdigest()=='b7c3b749cfc9122f0dce5d07bb1e743afb64feb496b299a3ffeee21a0462d970'
triples=list(combinations(range(18),3))
pairs=[]
for idx,word in enumerate(words):
    degree=[0]*18
    codegree=[[0]*18 for _ in range(18)]
    for tri,bit in zip(triples,word,strict=True):
        if bit=='0':continue
        assert bit=='1'
        for x in tri:degree[x]+=1
        for i,j in combinations(tri,2):codegree[i][j]+=1
    for i,j in combinations(range(18),2):
        if sorted((degree[i],degree[j]))==[80,82] and codegree[i][j]==7:pairs.append((idx,i,j))
dest.write_text(''.join(f'{n} {i} {j}\n' for n,i,j in pairs))
assert len(pairs)==248
