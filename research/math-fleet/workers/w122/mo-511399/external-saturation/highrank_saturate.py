"""Screen rational halving combinations on the original high-rank monic source curves."""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm,prod
from pathlib import Path
from sympy import primerange
import json,sys
from verify_thirds import add,formal_sum
from two_membership import half

def qmod(x,p):
    return x.numerator*pow(x.denominator,-1,p)%p

def point_mod(P,p):
    if P is None or P[0].denominator%p==0:return None
    return qmod(P[0],p),qmod(P[1],p)

def column(P,e,p):
    W=point_mod(P,p)
    if W is None:return (0,0,0)
    x,y=W;bits=[]
    for i,z in enumerate(e):
        value=(x-z)%p if x!=z else prod(z-r for j,r in enumerate(e) if j!=i)%p
        leg=pow(value,(p-1)//2,p);assert leg in (1,p-1);bits.append(int(leg!=1))
    assert sum(bits)%2==0
    return bits

def pivots(points,roots,M):
    basis={};witness=[];n=len(points)
    for p in primerange(3,M+1):
        if any(z.denominator%p==0 for z in roots):continue
        e=[qmod(z,p) for z in roots]
        if len(set(e))<3:continue
        cols=[column(P,e,p) for P in points]
        for j in range(2):
            row=sum(bits[j]<<k for k,bits in enumerate(cols))
            while row:
                k=row.bit_length()-1
                if k in basis:row^=basis[k]
                else:basis[k]=row;witness.append([int(p),j]);break
        if len(basis)==n:break
    return basis,witness

def kernel(basis,n):
    gen=[]
    for i in range(n):
        if i in basis:continue
        w=1<<i
        for k,row in sorted(basis.items()):
            if (w&row).bit_count()%2:w|=1<<k
        assert all((w&r).bit_count()%2==0 for r in basis.values());gen.append(w)
    return gen

def all_masks(gen):
    values=[0]
    for w in gen:values.extend([v^w for v in values])
    return sorted(values[1:])

def separated_by_depth(points,H,roots,A,B,M,depth):
    if depth==0:return False
    n=len(points);piv,_=pivots(points+[H],roots,M)
    for mask in all_masks(kernel(piv,n+1)):
        if not mask>>n&1:continue
        v=[-(mask>>i&1) for i in range(n)]
        residual=add(H,formal_sum(v,points,A,B),A,B)
        child=half(residual,roots,A,B)
        if child is not False and not separated_by_depth(points,child,roots,A,B,M,depth-1):return False
    return True

def run(r,M):
    roots=tuple(map(Q,r['roots']));A=-sum(roots);B=sum(x*y for x,y in combinations(roots,2));pts=[tuple(map(Q,T)) for T in r['points']]
    assert all(Y*Y==prod(X-e for e in roots) for X,Y in pts)
    tor=[(roots[0],Q(0)),(roots[1],Q(0))];steps=[]
    for turn in range(32):
        points=pts+tor;base,rows=pivots(points,roots,M);free=kernel(base,len(points))
        pending=[]
        for v in all_masks(free):
            w=[v>>i&1 for i in range(len(points))]
            S=formal_sum(w,points,A,B);H=half(S,roots,A,B)
            if H is not False:pending.append((v,H))
        if not pending:break
        merged=[]
        for v,H in pending:
            if H is None:continue
            larger,pr=pivots(points+[H],roots,M)
            depth=0
            if len(larger)<=len(base):
                if not separated_by_depth(points,H,roots,A,B,M,2):continue
                depth=2
            for i in range(len(pts)):
                if v>>i&1:
                    cost=lambda P: max(abs(P[0].numerator),P[0].denominator).bit_length()
                    merged.append((cost(H)-cost(pts[i]),v,i,H,pr,depth))
        if not merged:break
        _,v,i,H,pr,depth=min(merged,key=lambda x:x[0]);steps.append(dict(mask=v,basis_index=i,half=list(map(str,H)),separating_rows=pr,descent_depth=depth))
        pts[i]=H
    return dict(id=r['id'],root_count=len(roots),ngens=len(pts),steps=steps,final_rows=rows,final_nullity=len(free),
                final_kernel_generators=free,untreated=[(m,list(map(str,H)) if H else None) for m,H in pending],
                final_points=[list(map(str,P)) for P in pts],roots=list(map(str,roots)))
def main():
    data=json.load(open(sys.argv[1]));M=int(sys.argv[2])
    with open(sys.argv[3],'w',buffering=1) as f:
        for r in data:print(json.dumps(run(r,M),separators=(',',':')),file=f)
if __name__=='__main__':main()
