"""Validate the cardinality adders by unit propagation on representative inputs for every count."""
from collections import defaultdict
from pathlib import Path
import json
import random

root=Path(__file__).resolve().parent
lines=(root/'with-cardinality.cnf').read_text().splitlines()
nvars=int(lines[0].split()[2])
nbase=int((root/'h4.cnf').read_text().splitlines()[0].split()[3])
definitions=defaultdict(list)
for line in lines[1+nbase:]:
    clause=tuple(map(int,line.split()[:-1]))
    definitions[abs(clause[-1])].append(clause)
# Counter values are on the terminal 10 output bits. Forbidden-total clauses
# were appended last, and all have ten literals; logic gates have <=4.
forbidden=[c for c in definitions[nvars] if len(c)>4]
definitions[nvars]=[c for c in definitions[nvars] if len(c)<=4]
bits=tuple(abs(l) for l in forbidden[0])
assert all(tuple(map(abs,c))==bits for c in forbidden)
blocked={sum((1<<i) for i,l in enumerate(c) if l<0) for c in forbidden}
assert blocked==set(range(1<<len(bits)))-set(range(16,141))
assert set(definitions)==set(range(279,nvars+1))
assert all(set(abs(l) for l in c[:-1])==set(map(abs,cs[0][:-1])) and all(abs(l)<out for l in c[:-1])
           for out,cs in definitions.items() for c in cs)
permutations=[list(range(1,279)),list(reversed(range(1,279)))]
rng=random.Random(572625)
for i in range(2):
    xs=list(range(1,279))
    rng.shuffle(xs)
    permutations.append(xs)
for perm in permutations:
    for n in range(279):
        vals=[False]*(nvars+1)
        for v in perm[:n]:
            vals[v]=True
        for out,cs in definitions.items():
            forced=[row[-1]>0 for row in cs if not any(vals[abs(l)]==(l>0) for l in row[:-1])]
            assert len(forced)==1
            vals[out]=forced[0]
        val=sum(1<<i for i,k in enumerate(bits) if vals[k])
        assert val==n
        assert (val not in blocked)==(16<=n<=140)
print(json.dumps({'check':'Unit-propagated the appended CNF for four orders at each total count, checked all forbidden totals.','assignments':len(permutations)*279,'output_bits':bits,'min':16,'max':140}))
