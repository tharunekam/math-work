"""Directly validate all retained nine-site witnesses against their actual edges."""
from collections import Counter
from pathlib import Path
from itertools import combinations
from check_witnesses import read_models
import hashlib

p=Path(__file__).resolve().parent
models=read_models(p/'models.tsv')
counts=Counter();seen=set();parents=set()
for line in (p/'reduced-nine-retained.tsv').read_text().splitlines():
    root,*rest=map(int,line.split());row6,row7,row8,w=rest
    if (root,row6,row7,row8) in seen:raise ValueError('duplicate rooted assignment')
    seen.add((root,row6,row7,row8));parents.add(root)
    n,kind,_,base=models[root]
    if n!=6 or kind!='K':raise ValueError('unexpected nonretained terminal parent')
    edges=[[0]*9 for _ in range(9)]
    for i,j in combinations(range(6),2): edges[i][j]=edges[j][i]=base[i][j]
    for k,src in enumerate((row6,row7,row8),start=6):
        if not 0<=src<4**k:raise ValueError('invalid extension digits')
        for i in range(k):edges[i][k]=edges[k][i]=(src>>(2*i))&3
    identifier=w&65535;n,kind,pattern,_=models[identifier]
    if n!=9 or kind!='K':raise ValueError('invalid surviving pattern')
    sites=[w>>(16+4*i)&15 for i in range(9)];colors=[w>>(52+2*i)&3 for i in range(4)]
    if sorted(sites)!=list(range(9)) or sorted(colors)!=list(range(4)):raise ValueError('invalid relabellings')
    for (i,j),color in pattern:
        if edges[sites[i]][sites[j]]!=colors[color]:raise ValueError('wrong induced edge')
    counts[identifier]+=1
print(f'{len(seen)} distinct labelled terminal extensions, {len(parents)} distinct retained six-site parents, 36 unordered edges and both relabellings checked for each')
print(dict(sorted(counts.items())))
print('sha256',hashlib.sha256((p/'reduced-nine-retained.tsv').read_bytes()).hexdigest())
