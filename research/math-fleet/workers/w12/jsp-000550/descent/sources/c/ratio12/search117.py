"""Bounded search for a pair-field point on the previously unanchored quartic."""
import ast
import itertools
import json
from pathlib import Path
import numpy as np

rows=[ast.literal_eval(l[7:]) for l in Path('factors117.txt').read_text().splitlines() if l.startswith('FILTER ')]
assert len(rows)==48
def vectors():
    yield [0]*15
    for w in range(1,7):
        abc=(-2,-1,1,2) if w<=3 else (-1,1)
        for ids in itertools.combinations(range(15),w):
            for cs in itertools.product(abc,repeat=w):
                x=[0]*15
                for i,c in zip(ids,cs):x[i]=c
                yield x

def blocks():
    it=iter(vectors())
    while True:
        seg=list(itertools.islice(it,25000))
        if not seg:return
        yield np.array(seg,dtype=np.int32)

possible=[]
count=0
for V in blocks():
    mat=[]
    for p,root,c,bs,ofs,ds in rows:
        mat.append((V@np.array(bs,dtype=np.int32))%p)
    for j in range(5):
        for k in range(13):
            ids=np.arange(len(V));count+=len(V)
            for (p,_,c,_,ofs,ds),a in zip(rows,mat):
                n=(a[ids]+ofs[j]*ds[k])%p;d=ds[k]
                val=np.full(len(ids),c[4],dtype=np.int32)
                for h in range(3,-1,-1):
                    val=(val*n+c[h]*pow(d,4-h,p))%p
                sq=np.zeros(p,dtype=bool)
                sq[(np.arange(p,dtype=np.int32)**2)%p]=True
                ids=ids[sq[val]]
                if not len(ids):break
            possible.extend([[j+1,k+1,V[i].tolist()] for i in ids])
print(json.dumps(dict(presentations=count,number_of_embeddings=len(rows),survivors=possible)))
