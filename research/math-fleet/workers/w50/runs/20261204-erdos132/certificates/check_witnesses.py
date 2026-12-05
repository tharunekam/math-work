"""Check direct induced-edge witnesses. No graph canonization or search is used.

Usage: python check_witnesses.py models.tsv witnesses- 4 5 6 7 8 9 10
For every row the low 16 bits identify a model. Nibbles starting at bit 16
map the model's vertices to the row's sites. The pairs of bits from bit 52
on map its four colour names. Every record is one little-endian uint64.
"""
import hashlib
from collections import Counter
from itertools import combinations
from pathlib import Path
import struct
import sys


def read_models(path):
    result=[]
    for line in path.read_text().splitlines():
        ident,kind,size,edges=line.split(); n=int(size); assert int(ident)==len(result) and kind in {'K','F'}
        edges=tuple(map(int,edges));pairs=tuple(combinations(range(n),2));assert len(edges)==len(pairs) and all(0<=e<4 for e in edges)
        matrix=[[0]*n for _ in range(n)]
        for (i,j),c in zip(pairs,edges):matrix[i][j]=matrix[j][i]=c
        result.append((n,kind,tuple(zip(pairs,edges)),matrix))
    return result


def check_level(models,prefix,n):
    path=Path(f'{prefix}{n}.bin'); binary=path.read_bytes(); parents=[m for m in models if m[0]==n-1 and m[1]=='K'] if n>4 else [None]
    per_parent=4**(n-1) if n>4 else 4**6
    assert len(binary)==8*per_parent*len(parents),'wrong row count'
    records=iter(struct.iter_unpack('<Q',binary)); types=Counter(); tested=0
    basepos=[[0]*4 for _ in range(4)]
    for e,(i,j) in enumerate(combinations(range(4),2)):basepos[i][j]=basepos[j][i]=2*e
    for parent in parents:
        for row in range(per_parent):
            w,=next(records); num=w&65535; m,kind,edges,_=models[num]
            assert m<=n and (kind=='F' or m==n)
            sites=tuple((w>>(16+4*i))&15 for i in range(m)); colours=tuple((w>>(52+2*c))&3 for c in range(4))
            assert len(set(sites))==m and max(sites)<n and len(set(colours))==4
            for (a,b),c in edges:
                i,j=sites[a],sites[b]
                if n==4: true_colour=(row>>basepos[i][j])&3
                elif i==n-1: true_colour=(row>>(2*j))&3
                elif j==n-1: true_colour=(row>>(2*i))&3
                else: true_colour=parent[3][i][j]
                if colours[c]!=true_colour:raise ValueError((n,tested,num,i,j,colours[c],true_colour))
            types[(kind,m)]+=1;tested+=1
    assert next(records,None) is None
    print(f'n={n} rows={tested} SHA256={hashlib.sha256(binary).hexdigest()} '+str(dict(sorted(types.items()))),flush=True)


if __name__=='__main__':
    data=read_models(Path(sys.argv[1])); prefix=sys.argv[2]
    if not __debug__:raise SystemExit('Run the checker with Python assertions enabled')
    for n in map(int,sys.argv[3:]):check_level(data,prefix,n)
