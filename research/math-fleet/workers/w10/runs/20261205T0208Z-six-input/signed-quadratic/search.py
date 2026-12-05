"""Quadratic ordinate perturbations: exact grid, origin section and prescribed-root slices."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd,isqrt,lcm,prod
from pathlib import Path
import json,sys

out=Path(__file__).resolve().parent
sys.path.insert(0,str(out.parent/'signed-interpolation'))
from hunt import mul,evaluate,isqrtq

def basis(X,Y):
    nodes=[]
    for i,x in enumerate(X):
        G=reduce(mul,([-z,1] for j,z in enumerate(X) if i!=j),[1])
        nodes.append([Q(c,evaluate(G,x)) for c in G])
    Qs=[[sum(Y[i]*X[i]**k*nodes[i][j] for i in range(5)) for j in range(5)] for k in range(3)]
    den=lcm(*(t.denominator for row in Qs for t in row))
    E=[[int(t*den) for t in row] for row in Qs]
    assert all(evaluate(E[k],x)==den*y*x**k for x,y in zip(X,Y) for k in range(3))
    return den,E
def checked(abc,X,Y,den,E,u,v,stats,answer):
    D=lcm(u.denominator,v.denominator);U=int(u*D);V=int(v*D)
    m=[E[2][j]*D+E[1][j]*U+E[0][j]*V for j in range(5)]
    L=m[4];W=den*D*D
    if L==0:stats['trivial_scalar']+=1;return
    f0=reduce(mul,([1,a] for a in abc),[1])+[0]
    h2=[V*V,2*U*V,U*U+2*D*V,2*D*U,D*D]
    P=[z*W*W-4*L*b*D*D+4*L*L*c for z,b,c in zip(f0,m,h2)]
    assert P.pop()==0
    K=isqrt(P[0]) if P[0]>0 else 0
    if not K or K*K!=P[0]:stats['origin_failure']+=1;return
    if any(b<=0 or b%P[0] for b in P[1:]):stats['coefficient_failure']+=1;return
    sizes=[b//P[0] for b in P[1:]]
    import sympy as sp
    z=sp.Symbol('z')
    roots=sp.polys.polytools.ground_roots(sp.Poly(z**3-sizes[0]*z**2+sizes[1]*z-sizes[2],z))
    if len(roots)!=3 or any(x.q!=1 or x<=0 for x in roots):stats['root_failure']+=1;return
    a=tuple(sorted(map(int,roots)));ords=[Q(abs(y*W-2*L*(D*x*x+U*x+V)),K) for x,y in zip(X,Y)]
    assert all(y.denominator==1 and y>0 and prod(1+k*x for k in a)==y*y for x,y in zip(X,ords))
    stats['valid']+=1;answer.append(dict(abc=a,u=str(u),v=str(v),ordinates=list(map(int,ords))))
def grid(abc,X,Y,L,E):
    stats=Counter();ans=[]
    # Primitive common-denominator square box, no repeated (u,v).
    for D in range(1,5):
        D2=D*D;W=(L*D2)**2
        for U in range(-32,33):
            l0=D*E[2][4]+U*E[1][4];m0=D*E[2][0]+U*E[1][0]
            for V in range(-32,33):
                if gcd(D,gcd(U,V))!=1:continue
                stats['tested']+=1;l=l0+V*E[0][4]
                if not l:stats['trivial_scalar']+=1;continue
                k2=W-4*l*(m0+V*E[0][0])*D2+4*l*l*V*V
                if k2<=0 or isqrt(k2)**2!=k2:stats['origin_failure']+=1;continue
                checked(abc,X,Y,L,E,Q(U,D),Q(V,D),stats,ans)
    return stats,ans
def param(abc,X,Y,L,E):
    # Fix v; H4=d2+d1*u+d0*v is a free parameter ell because d1!=0.
    # H(0)=alpha*ell+beta(v).  K=1+z*ell.
    stats=Counter();ans=[];A,B,C=(Q(e[4],L) for e in E);Z0,Z1,Z2=(Q(e[0],L) for e in E)
    assert B
    alpha=Z1/B;vals=sorted({Q(n,d) for d in range(1,4) for n in range(-9,10)})
    for v in vals:
        beta=Z2+Z0*v-alpha*(C+A*v)
        # K^2=1-4*beta*ell+4*(v^2-alpha)*ell^2.
        for z in vals:
            stats['tested']+=1
            den=z*z-4*(v*v-alpha);num=-4*beta-2*z
            if den==0:
                stats['line_degenerate' if num==0 else 'origin_only']+=1;continue
            ell=num/den;u=(ell-C-A*v)/B
            assert (1+z*ell)**2==1-4*ell*(alpha*ell+beta)+4*ell*ell*v*v
            checked(abc,X,Y,L,E,u,v,stats,ans)
    return stats,ans
def branch(abc,X,Y,L,E,bound):
    stats=Counter();ans=[];a,b,c=abc;A,B,C=[e[4] for e in E];T=B*B-A*C;assert A
    for n in range(1,bound+1):
        stats['tested']+=1
        f=(n-a)*(n-b)*(n-c);M=prod(1+n*x for x in X);NB=n*B+A
        disc=(T*M)**2+L*L*A*n*NB*f*M
        if disc<0 or (q:=isqrt(disc))**2!=disc:continue
        r=-Q(1,n);b1=Q(NB,n);c1=C-r*B
        if b1:
            # beta,alpha etc scaled by L; scaled discriminant root = q/M.
            ts={Q(B*b1+A*c1+eps*Q(q,M),2*A*b1) for eps in [1,-1]}
        else:
            # (B-A*t)*c1 = L^2*f*n²/(4*M).
            k=Q(L*L*f*n*n,4*M)
            if not c1:
                assert k;continue
            ts={Q(B-k/c1,A)}
        for t in ts:
            u=-(r+t);v=r*t
            assert (C-r*B-t*b1)*(B-A*t)==Q(L*L*f*n*n,4*M)
            stats['rational_other_roots']+=1
            checked(abc,X,Y,L,E,u,v,stats,ans)
    return stats,ans
if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('mode',choices=['grid','param','branch']);arg=parser.parse_args()
    rows=json.loads((out.parent/'published/table.json').read_bytes());allst=Counter();tot=[];forms=[]
    for i,row in enumerate(rows):
        abc=row['abc'];X,y0=zip(*row['marks']);assert all(y*y==prod(1+a*x for a in abc) for x,y in row['marks'])
        for j in range(16):
            Y=[y*(-1 if k and j>>(k-1)&1 else 1) for k,y in enumerate(y0)];L,E=basis(X,Y)
            if arg.mode=='grid':st,ans=grid(abc,X,Y,L,E)
            elif arg.mode=='param':st,ans=param(abc,X,Y,L,E)
            else:st,ans=branch(abc,X,Y,L,E,10000)
            allst+=st;tot.extend(dict(form=[i,j],**a) for a in ans)
            forms.append(dict(form=[i,j],counts=st))
    known={tuple(r['abc']) for r in rows};new={tuple(a['abc']) for a in tot}-known
    (out/(arg.mode+'.json')).write_text(json.dumps(dict(statistics=allst,valid=tot,new_models=sorted(new),forms=forms),separators=(',',':'))+'\n')
    print(arg.mode,allst,'models',sorted(new),flush=True)
    if new:
        sys.path.insert(0,str(out.parent/'signature/prerequisites'));from follow import search
        with (out/(arg.mode+'-projected.jsonl')).open('w') as f:
            for abc in sorted(new):
                r=search(abc,10**160,1000000)
                if r['status']=='completed':
                    marks=dict(r['marks'])
                    for w in tot:
                        if tuple(w['abc'])==abc:assert all(marks[x]==y for (x,_),y in zip(rows[w['form'][0]]['marks'],w['ordinates']))
                print(json.dumps(r),file=f,flush=True)
