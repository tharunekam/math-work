"""Unsieved, exact verification of a chosen asymmetric core and all its mixed rectangles."""
import argparse
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt
from pathlib import Path


def vertices(first,second,exclude,qmax):
    out=[]
    for q in range(1,qmax+1):
        n=(second-first)*q*q
        for left in range(1,isqrt(n)+1):
            if n%left:continue
            right=n//left
            if (right-left)%2:continue
            root=(right-left)//2
            if gcd(root,q)!=1:continue
            val=F(root*root,q*q)-first
            if val not in exclude:out.append(val)
    assert len(out)==len(set(out))
    return sorted(out)


def rectangles(rows,cols,adj,rev):
    common={}
    for i,neighbours in enumerate(adj):
        for a,b in combinations(sorted(neighbours),2):
            common.setdefault((a,b),[]).append(i)
    result=set();integral=0
    for pair,rr in common.items():
        for three in combinations(rr,3):
            choice=tuple(sorted(rows[i] for i in three))+tuple(sorted(cols[i] for i in pair))
            if all(v.denominator==1 for v in choice):integral+=1
            else:result.add((rev,choice))
            assert not (set.intersection(*(adj[i] for i in three))-set(pair))
    return result,integral


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--raw',required=True,type=Path);p.add_argument('--core',type=int,nargs=4,required=True)
    p.add_argument('--q',type=int,required=True);o=p.parse_args();a,b,c,d=o.core
    A,B=[0,c*c-a*a],[a*a,b*b]
    rows=vertices(*B,set(A),o.q);cols=vertices(*A,set(B),o.q)
    adj=[set() for _ in rows]; rev=[set() for _ in cols];edges=0
    nums=[(z.numerator,z.denominator) for z in cols]
    for i,x in enumerate(rows):
        for j,(n,q2) in enumerate(nums):
            top=x.numerator*q2+n*x.denominator
            if top>=0 and isqrt(top)**2==top:
                adj[i].add(j);rev[j].add(i);edges+=1
    r1,i1=rectangles(rows,cols,adj,0);r2,i2=rectangles(cols,rows,rev,1)
    seen=set();data=None
    for line in o.raw.read_text().splitlines():
        k,*v=line.split()
        if list(map(int,v[:4]))!=o.core:continue
        if k=='core':data=list(map(int,v[4:]));continue
        assert k=='rectangle'
        pts=list(map(F,v[5:]))
        seen.add((int(v[4]),tuple(sorted(pts[:3]))+tuple(sorted(pts[3:]))))
    assert (r1|r2)==seen
    assert data is not None and [data[i] for i in (0,1,3,4,5)]==[len(rows),len(cols),edges,len(seen),i1+i2]
    print(f'No-sieve check {a,b,c,d}, q≤{o.q}: {len(rows)} × {len(cols)} vertices, {edges} edges; '
          f'{len(r1)} and {len(r2)} mixed rectangles in the two orientations, no complete extension.')
if __name__=='__main__':main()
