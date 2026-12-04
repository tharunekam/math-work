"""Partial rank screen for a diameter path consisting of twelve near-opposite edges."""
from collections import Counter
from itertools import product

def words():
    # The missing near-opposite edge is E12; the surrogate short chord is S6.
    # Give the two missing common-parent sides no label; all remaining side ranks are 1..3.
    for b in product(*(range(1,3) if i in (12,0,1,2,3,4) else (0,) if i in (5,11) else range(1,4) for i in range(13))):
        if b[12]==b[0]==b[1]==b[2]==b[3]==b[4] and len({b[i] for i in range(6,11)})==1:continue
        pairs={tuple(sorted((b[(i+5)%13],b[(i+12)%13]))) for i in range(13) if 12 not in (i,(i+6)%13,(i+12)%13)}
        assert all(0 not in pair for pair in pairs)
        p={}
        for k in sorted(pairs,key=sum):
            p[k]=max([1]+[v+1 for j,v in p.items() if all(a<=c for a,c in zip(j,k))])
        if max(p.values())>3:continue
        ts={}
        for i in [0,1,2,3,4,7,8,9,10]:
            u,v=sorted([b[(i-1)%13],b[i]])
            key=(u,v,-b[(i+6)%13])
            ts[key]=min(ts.get(key,4),3 if i<5 else 4)
        ords={}
        for k in sorted(ts,key=sum):
            ords[k]=max([k[1]+1]+[v+1 for j,v in ords.items() if all(a<=c for a,c in zip(j,k))])
        if any(ords[k]>ts[k] for k in ts):continue
        yield b,ts,ords,pairs

if __name__=='__main__':
    n=Counter()
    for b,*_ in words():n[tuple(sorted(set(b)-{0}))]+=1
    print(n,flush=True)
