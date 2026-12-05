"""Enumerate all positive normalizations of individually torsion-shifted, commonly translated Campbell marks."""
from fractions import Fraction as Q
from math import ceil,gcd,isqrt,lcm,prod
from pathlib import Path
import json
from pair_bound import MODELS,model,bound,add

def qfloor(v):return v.numerator//v.denominator

def source_options(A,B,points):
    tors=[None,(Q(-A),Q(0)),(Q(0),Q(0)),(Q(B),Q(0))]
    def orbit(P):
        return {(Z[0],s*Z[1]) for T in tors if (Z:=add(A,B,P,T)) is not None for s in [-1,1]}
    return [orbit(P) for P in points]

def shifts_with_tiny_mark(A,B,H):
    limit=Q(A*(H-B),B*(A+B))
    rows=[]; stats=dict(denominators=0,originsTested=0,rationalOrigins=0,shortStepOrigins=0,boundedMarks=0)
    for d in range(1,isqrt(max(0,ceil(limit)-1))+1):
        v=d*d;stats['denominators']+=1
        # h>=u(u+Av)/(Av), so any valid origin has u²<A v H.
        high=isqrt(ceil(A*v*H)-1)
        for u in range(B*v+1,high+1):
            if gcd(u,d)!=1:continue
            stats['originsTested']+=1
            args=(u+A*v,u,u-B*v)
            w=prod(args)
            if isqrt(w)**2!=w:continue
            stats['rationalOrigins']+=1
            m=lcm(*args); O=Q(u,v); h=Q(m,v)
            if O+h>H:continue
            stats['shortStepOrigins']+=1
            abc=tuple(m//n for n in args)
            assert gcd(*abc)==1 and 0<abc[0]<abc[1]<abc[2]
            marks=[]
            for mark in range(1,qfloor((H-O)/h)+1):
                z=prod(1+c*mark for c in abc);y=isqrt(z)
                if y*y==z:
                    X=O+h*mark;Y=Q(isqrt(w),d**3)*y
                    assert Y*Y==X*(X+A)*(X-B)
                    marks.append((mark,(X,Y)));stats['boundedMarks']+=1
            if marks:rows.append((O,h,abc,marks))
    return rows,stats

def injective(row, i=0, used=frozenset()):
    if i==len(row):return []
    for t in row[i]:
        if t not in used:
            rest=injective(row,i+1,used|{t})
            if rest is not None:return [t]+rest
    return None

def test(A,B,points,H,i,j):
    choices=source_options(A,B,points)
    models,stats=shifts_with_tiny_mark(A,B,H)
    best=0;choices_tested=0;hits=[];records=[]
    for O,h,abc,small in models:
        shifts=set()
        for _,(X,Y) in small:
            for k in [i,j]:
                # signs of the target ordinate are redundant modulo simultaneous inversion
                for U,V in choices[k]:
                    T=add(A,B,(X,Y),(U,-V))
                    shifts.add(T)
        top=0
        for T in shifts:
            choices_tested+=1;rows=[]
            for ch in choices:
                row=set()
                for P in ch:
                    Z=add(A,B,T,P)
                    if Z is None:continue
                    x=(Z[0]-O)/h
                    if x>0 and x.denominator==1:
                        z=prod(1+a*x.numerator for a in abc)
                        assert isqrt(z)**2==z
                        row.add(int(x))
                rows.append(sorted(row))
            occupied=sum(bool(r) for r in rows);top=max(top,occupied);best=max(best,occupied)
            if occupied==len(points):
                labels=injective(rows)
                if labels:
                    hits.append(dict(abc=abc,inputs=labels,roots=[isqrt(prod(1+a*t for a in abc)) for t in labels],translation=T))
        records.append(dict(O=O,h=h,abc=abc,small=[t for t,_ in small],shifts=len(shifts),maxNonempty=top))
    return dict(counts=stats,tinyAnchoredModels=records,translationsTested=choices_tested,maxNonempty=best,solutions=hits)

def main():
    for k,row in enumerate(MODELS):
        A,B,points,chart=model(row);H,i,j,L=bound(A,B,points)
        out=dict(curve=k,AB=[A,B],chart=chart,components=['identity' if x>=B else 'bounded' for x,y in points],markedXs=row['xs'],pair=[i,j],differenceXs=L,H=H,denominatorBound=Q(A*(H-B),B*(A+B)),**test(A,B,points,H,i,j))
        print(json.dumps(out,default=str,separators=(',',':')),flush=True)
if __name__=='__main__':main()
