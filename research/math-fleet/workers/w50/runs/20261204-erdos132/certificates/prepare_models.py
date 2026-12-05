"""Prepare four-colour patterns from the independently checked upstream tables.

The source is alonamit1729/planar-distance-sets at commit
2291ca086a40cbe91af37edcaaa608d5d0b4cab1, seven-distances/certificates.
The 4-site base is generated directly. Each F row has an algebraic certificate.
"""
import gzip
import itertools
import json
import sys
from pathlib import Path

source=Path(sys.argv[1]); target=Path(sys.argv[2])

def key(table,perm):
    relabel={}; output=[]
    for i,j in itertools.combinations(perm,2):
        c=table[tuple(sorted((i,j)))]; output.append(relabel.setdefault(c,len(relabel)))
    return tuple(output)

four=set(); pairs=list(itertools.combinations(range(4),2)); perms=list(itertools.permutations(range(4)))
for pattern in itertools.product(range(4),repeat=6):
    graph=dict(zip(pairs,pattern));four.add(min(key(graph,p) for p in perms))
rows=[]
for p in four:rows.append((4,'F' if max(p)==0 else 'K',p))
for n in range(5,10):
    for p in json.loads((source/f'L{n}.json').read_text())['patterns']:
        if max(p)<4:rows.append((n,'K',tuple(p)))
    if n<=7:
        with gzip.open(source/f'four-{n}.jsonl.gz','rt') as stream:
            for line in stream:rows.append((n,'F',tuple(json.loads(line)['pattern'])))
rows.sort();target.write_text(''.join(f'{i} {status} {n} {"".join(map(str,p))}\n' for i,(n,status,p) in enumerate(rows)))
print(len(rows),'model indices')
