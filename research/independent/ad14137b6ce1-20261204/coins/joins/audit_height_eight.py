"""Replay h8 prefix catalogs in the two-budget encoding and the actual h8 bin gate."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json
import audit_h7_integration as grid
from finite_height_seven import rooms


ROOT=Path(__file__).resolve().parent


def use_budget(m):
    grid.M=m
    grid.N=m+1
    grid.ALL=(1<<(grid.N**2))-1
    grid.NOT_LAST_NEG=sum(((1<<m)-1)<<(grid.N*p) for p in range(grid.N))
    for func in (grid.bounds,grid.odd,grid.bad_count):
        func.cache_clear()


def event_maxima(s,m,W,d,shift):
    # Independent scalar sweep of all inclusive residual entry/exit events.
    E=sorted((b<<s)+sum(1<<j for j in ds) for k in range(m+1)
             for ds in combinations(range(s),k) for b in range(m-k+1))
    assert len(E)==sum((m-k+1)*comb(s,k) for k in range(m+1))
    i=j=occupancy=0
    bins={}
    while i<len(E) or j<len(E):
        a=E[i]-W+1 if i<len(E) else E[-1]+2
        z=E[j]+1 if j<len(E) else E[-1]+2
        start=min(a,z)
        if a==start:
            i+=1
            occupancy+=1
        if z==start:
            j+=1
            occupancy-=1
        if occupancy:
            end=min(E[i]-W+1 if i<len(E) else E[-1]+2,
                    E[j]+1 if j<len(E) else E[-1]+2)
            for b in range((start+shift)//d,(end-1+shift)//d+1):
                bins[b]=max(bins.get(b,0),occupancy)
    return sum(bins.values())


def main():
    read=lambda p:json.loads(p.read_bytes())
    saved=read(ROOT/'height-eight-receipt.json')['rows']
    R=rooms()
    extra=read(ROOT.parent/'lower-tail/separated-lower-rooms.json')['room']
    for q,row in extra.items():
        if int(q) in R:
            for j,room in row.items():
                a=R[int(q)]
                a[int(j)]=min(a.get(int(j),F(9)),F(room))
    for j,v in read(ROOT.parent/'archive/resume-basis/height3-exact-rooms.json')['room'].items():
        R[3][int(j)]=min(R[3].get(int(j),F(9)),F(v))
    def lower(q,j):
        if q<=2:return F(0)
        t=R[q]
        threshold=t[min(j,max(t))] if j>=min(t) else F(9)
        return min(threshold,F(3,64)) if 64*q<=7*j else threshold
    all_cap=0
    for h in (7,8):
        use_budget(h-1)
        for q in range(3,h):
            assert all(lower(q,j+1)<=lower(q,j) for j in range(min(R[q]),150))
        rows=saved[str(h)]
        future=F(3,64)
        for s in reversed(range(3*h+1,(64*h+6)//7)):
            row=rows[str(s)]
            B=1<<s
            W=int(row['W'])
            kind=row['kind']
            if kind=='catalog':
                reserve=F(row['reserve'])
                assert row['bad']==0
                assert event_maxima(s,h-1,W,row['d'],row['shift']) == int(row['upper'])
            elif kind=='fingerprint':
                M=sum((h-i)*comb(s,i) for i in range(h))
                assert W==(4**(2*h-1)-1)//3+2*M*M+1
                reserve=F(0)
            else:
                l=row['l']
                if kind=='allcaps':
                    caps=((h-1,h-1),)*l
                    reserve=F(1<<(l+1),B)+max(lower(q,s-l+q-1) for q in range(3,h))
                else:
                    assert kind=='prefix'
                    reserve=F(row['reserve'])
                    caps=[]
                    for e in reversed(range(l)):
                        curr=[]
                        for terminal in (1,0):
                            lim=F(1<<(l+terminal),B)
                            valid=[q<=s-e and (q<=2 or lim+lower(q,s-e)<reserve) for q in range(1,h)]
                            curr.append(next((i for i,ok in enumerate(valid) if not ok),h-1))
                        caps.append(tuple(curr))
                    caps=tuple(caps)
                assert grid.bad_count(caps)==row['bad']
                assert int(row['upper'])<W
                all_cap+=1
            future=F(W+(1<<h),B)+max(future,reserve,max(lower(q,s-h+q+1) for q in range(3,h)))
            assert F(row['room'])==future
        if h==7:
            prior=read(ROOT/'height-seven-receipt.json')['rooms']
            R[7]={int(s):min(F(r['room']),F(prior[s]['room'])) for s,r in rows.items()}
    assert future==F(265770766303,274877906944)<F(98,100)
    print(f"{all_cap} two-budget counts and all 91 room rows matched, including the 1,058,373-residual sweep.")


if __name__=='__main__':
    main()
