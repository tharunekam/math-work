"""Check projected physical cap rays, recover the three negative marks, and test every pivot."""
import itertools as it, json
from pathlib import Path
from collections import Counter
import numpy as np

powers=3**np.arange(7)
V=(np.arange(2187)[:,None]//powers)%3
op=(-V%3)@powers
ray=np.minimum(np.arange(2187),op)
def add(a,b):
    return ((V[a]+V[b])%3)@powers
def sec(a,b):
    return (int(ray[add(a,b)]),int(ray[add(a,op[b])]))
def plane(b):
    return {int(ray[(q@V[b[:3]]%3)@powers]) for q in np.array(list(it.product(range(3),repeat=3)))}-{0}
def check(C,blocks):
    U=set(C)
    if len(U)!=len(C) or not all(C):return None
    if any(U.intersection(sec(a,b)) for a,b in it.combinations(C,2)):return None
    occupied=set(); double=set()
    for labels in blocks:
        b=[C[i] for i in labels];f=plane(b);short=set(b)
        if len(f)!=13 or len(f&U)!=4 or not short <= f:return None
        ordinary=f-short
        if ordinary&occupied:return None
        occupied.update(ordinary)
        double.update(it.combinations(sorted(labels),2))
    for h in range(4):
        curr=set()
        for j in range(len(C)):
            if h!=j and tuple(sorted((h,j))) not in double: curr.update(sec(C[h],C[j]))
        if curr&occupied or curr&U:return None
        occupied.update(curr)
    return occupied
def recover(C):
    G=V[C[:12]].T@V[C[:12]]%3
    cols=[G[j]@powers for j in range(7)]
    span={0}
    for v in cols:span|={int(add(t,m)) for t in list(span) for m in (v,op[v])}
    if len(span)!=27:return []
    pool=sorted({int(ray[x]) for x in span}-{0})
    T={x:np.outer(V[x],V[x]) for x in pool}
    return [n for n in it.combinations(pool,3) if np.array_equal((T[n[0]]+T[n[1]]+T[n[2]])%3,G)]
def pivots(C,O):
    bad=set(C)|set(O)
    for a,b in it.combinations(C,2):bad.update(sec(a,b))
    for a in C:
        for b in O:bad.update(sec(a,b))
    return [int(z) for z in np.flatnonzero(ray==np.arange(2187)) if z and z not in bad]
def main():
    layouts=json.loads(Path('templates-282.json').read_text());rows=[]
    for line in Path('seven-kernel-positives.tsv').read_text().splitlines():
        i,mask,d,a,b,*cs=map(int,line.split());n=layouts[i]['ncore']; C=cs[3:]
        orig=C[:n];neg=recover(orig); assert neg==[tuple(cs[:3])]
        assert not (set(C[:12])&set(neg[0]))
        blocks=layouts[i]['blocks'];O=check(C,blocks);assert O is not None
        Z=pivots(C,O)
        row=dict(layout=i,mask=mask,dimension=d,kernel=[a,b],coordinates=C,negatives=neg[0],ordinary=len(O),possible_inside_pivots=[z for z in Z if z<3**d],outside_pivots=sum(z>=3**d for z in Z))
        print(i,mask,d,a,len(row['possible_inside_pivots']),row['outside_pivots'])
        rows.append(row)
    Path('seven-pivot-domains.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
if __name__=='__main__':main()
