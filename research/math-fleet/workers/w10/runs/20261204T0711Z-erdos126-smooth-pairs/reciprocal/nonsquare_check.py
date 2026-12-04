"""Frozen geometric and arithmetic checks on specified input rectangles."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd,isqrt,lcm
import json
from pathlib import Path

def primes(n):
    s=bytearray([1])*(n+1)
    s[:2]=b"\0\0"
    for p in range(2,isqrt(n)+1):
        if s[p]: s[p*p::p]=bytes(len(s[p*p::p]))
    return [i for i in range(2,n+1) if s[i]]

def calc(Y,y,H,table):
    X=[x for x in range(max(Y)+1,H+1) if all(table[x-v] for v in Y)]
    Xreflect={x for x in X if all(table[x+v] for v in Y)}
    fibers=defaultdict(list)
    for x in X:
        for v in Y:
            d=x*v
            if isqrt(d)**2!=d:fibers[d].append(x)
    best=None;reflect=None
    for d,rs in sorted(fibers.items()):
        sym=[r for r in rs if r in Xreflect]
        if sym and (reflect is None or len(sym)>len(reflect[1])):reflect=d,sym
        if best and len(rs)<2*len(best[2])-1:continue
        hs=defaultdict(list)
        for r,s in combinations_with_replacement(rs,2):
            a=r*s+d;b=r+s;k=gcd(a,b)
            hs[a//k,b//k].append((r,s))
        for h,pairs in hs.items():
            if best is None or len(pairs)>len(best[2]):best=d,h,pairs
    P=primes(y)
    def normalize(qq):
        assert len(set(qq))==len(qq)
        den=lcm(*(q.denominator for q in qq))
        aa=[int(q*den) for q in qq]
        g=gcd(*aa)
        aa=sorted(q//g for q in aa)
        assert min(aa)>0
        for m in aa+[r+s for r,s in combinations(aa,2)]:
            for p in P:
                while m%p==0:m//=p
            assert m==1
        return aa
    bw=rw=None
    if best:
        d,dh,pairs=best
        h=Fraction(*dh)
        def vertex(r):return (h*(r*r+d)-2*d*r)/(r*r-d)
        for r,s in pairs:
            assert (r-h)*(s-h)==h*h-d and vertex(r)==vertex(s)
        vals=[vertex(r) for r,s in pairs]
        for i,(r,rr) in enumerate(pairs):
            for j,(s,ss) in enumerate(pairs):
                def unit(a,b):
                    return Fraction(4*(a*b-d)**2,(a*a-d)*(b*b-d))
                assert ((vals[i]+vals[j])**2/(vals[i]*vals[j]))**2==unit(r,s)**2*unit(r,ss)**2/(unit(r,rr)*unit(s,ss))
        bw=dict(D=d,H=str(h),r_pairs=pairs,integers=normalize(vals))
    if reflect:
        d,rs=reflect;rw=dict(D=d,r=rs,integers=normalize([Fraction(r*r+d,r*r-d) for r in rs]))
    return dict(y=y,Y=Y,upper_x=H,eligible_x=len(X),eligible_reflection_x=len(Xreflect),nonsquare_products=len(fibers),torus=bw,reflection=rw)

def main():
    out=[]
    for y,H,limit in [(19,1200,20),(37,3200,36),(79,5000,60),(97,5000,90),(997,900,300)]:
        table=bytearray([1])*(H+limit+1)
        table[0]=0
        for p in primes(len(table)-1):
            if p>y:table[p::p]=bytes(len(table[p::p]))
        yy=[list(range(1, min(limit,y//2)+1)),[d for d in range(1,limit+1) if 2520%d==0],[d for d in range(1,limit+1) if 166320%d==0]]
        if y==997:yy=yy[:1]
        for offsets in yy:out.append(calc(offsets,y,H,table))
    path=Path(__file__).with_name("nonsquare-check.json")
    path.write_text(json.dumps({"scope":"Best match in each prescribed difference rectangle at a nonsquare D for the two descent criteria independently. No global clique maximum or asymptotic bound.","rows":out},separators=(',',':'))+'\n')
    print([(r["y"],len(r["Y"]),len((r["torus"] or {}).get("integers",[])),len((r["reflection"] or {}).get("integers",[]))) for r in out])

if __name__=="__main__":main()
