"""Independently enumerate the full rational torsion groups of the two rank-zero models."""
import json
from fractions import Fraction as Q
from itertools import product
from math import gcd,prod
from pathlib import Path

def kernel(n):
    if n<0:return -kernel(-n)
    k=1;i=2
    while i*i<=n:
        odd=False
        while n%i==0:n//=i;odd=not odd
        if odd:k*=i
        i+=1
    return k*n

def verify_local(A,B,Ms):
    def signed(ds):
        return [s*i for i in range(1,ds+1) if ds%i==0 and kernel(i)==i for s in (-1,1)]
    allowed=[t for t in product(signed(A*B),signed(A*(B-A)),signed(B*(B-A))) if t[2]>0 and kernel(prod(t))==1]
    counts=[len(allowed)]
    for m in Ms:
        residues={q*q%m for q in range(m)}
        for t in list(allowed):
            first={t[0]*i%m for i in residues}
            other=[{d*i%m for i in residues} for d in t[1:]]
            possible=any(gcd(gcd(u,v),m)==1 and (u+A*v*v)%m in other[0] and (u+B*v*v)%m in other[1] for u in first for v in range(m))
            if not possible:allowed.remove(t)
        counts.append(len(allowed))
    return counts,sorted(allowed)

def group(a,b,c,y):
    A=a*b*c;B=a*b+a*c+b*c;C=a+b+c
    def add(P,Q0):
        if P is None:return Q0
        if Q0 is None:return P
        x,y=P;t,z=Q0
        if x==t:
            if y==-z:return None
            lam=(3*x*x+2*B*x+A*C)/(2*y)
        else:lam=(z-y)/(t-x)
        s=lam*lam-B-x-t
        return s,lam*(x-s)-y
    gens=[(Q(A),Q(A*y)),(Q(-a*b),Q(0)),(Q(-a*c),Q(0))]
    points={None};front={None}
    while front:
        nxt={add(p,g) for p in front for g in gens}-points
        points|=nxt;front=nxt
        assert len(points)<=16
    for p in points:
        if p is None:continue
        u,v=p
        assert v*v==(u+a*b)*(u+a*c)*(u+b*c)
    coords=sorted(set(p[0]/A for p in points if p is not None))
    return {'point_count':len(points),'positive_integer_x':[int(q) for q in coords if q>0 and q.denominator==1],'all_finite_abscissas':[str(q) for q in coords]}

def main():
    prev=json.loads(Path('descent.json').read_text());rows=[]
    for a,b,c,y,Ms,e in [(1,4,9,10,[64],prev[0]),(3,8,35,36,[64,81],prev[1])]:
        counts,classes=verify_local(*e['root_gaps'],Ms)
        assert classes==list(map(tuple,e['surviving_square_classes']))
        assert counts==[e['candidate_count']]+[k for m,k in e['local_stages']]
        row=group(a,b,c,y)
        assert row['positive_integer_x']==[1] and row['point_count'] in (12,16)
        rows.append({'abc':[a,b,c],'local_counts':counts,**row})
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()
