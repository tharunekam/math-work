"""Effective all-height normalization in the common square-class sector."""
import argparse,json
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
from sympy import divisors
from rational_subgroup_origins import normalize

def bound(n,d):
    """Largest nonnegative t for which d*t*t<n."""
    return isqrt((n-1)//d)

def enumerate_T(p,q):
    assert 0<p<q and gcd(p,q)==1
    A=q*(q-p)
    max_h=bound(p**3,A)
    max_j=bound(p*q*q,A)
    tested=0
    abscissas=set()
    for H in range(1,max_h+1):
        lo=q*H//p+1
        # The third numerator w is positive, hence (p*J-q*H)^2 < q*(q-p)*H^2.
        hi=min(max_j,(q*H+isqrt(A*H*H-1))//p)
        for J in range(lo,hi+1):
            if gcd(H,J)>1:continue
            tested+=1
            m=p*J-q*H
            T=F((p*J*J-q*H*H)**2,4*H*J*(J-H)*m)
            N,D=T.as_integer_ratio()
            if T<=q or A*D*D>=p*N:continue
            vals=(N,N-p*D,N-q*D)
            if all(isqrt(n)**2==n for n in vals):
                abscissas.add(T)
    return tested,abscissas,max_h,max_j

def run(p,q):
    tests,xs,H,J=enumerate_T(p,q)
    result=normalize(tuple(map(F,(0,p,q))),xs)
    return dict(p=p,q=q,h_max=H,j_max=J,rational_slopes=tests,
                abscissas=sorted(str(x) for x in xs),quotients=result['quotients'],
                models=result['models'])

def fast_T(p,q):
    """Enumerate reduced slopes using gcd(p J²-q H²,p J-q H) | p q(q-p)."""
    A=q*(q-p)
    hmax=bound(p**3,A)
    jmax=bound(p*q*q,A)
    out=set()
    S=p*q*(q-p)
    tested=0
    ds=[int(d) for d in divisors(S) if d<=p*jmax]
    by_modulus={}
    # Only O(hmax log hmax) pairs t,H satisfy t*H <= hmax.
    # Index divisors by the required residue instead of scanning all of them.
    for t in range(1,hmax+1):
        s=gcd(p,t);M=p//s
        if s>hmax//t:continue
        if M not in by_modulus:
            table={}
            for d in ds:table.setdefault(d%M,[]).append(d)
            by_modulus[M]=table
        residues=by_modulus[M]
        multiplier=(-q*pow(t//s,-1,M))%M
        for H in range(s,hmax//t+1,s):
            for d in residues.get((H//s*multiplier)%M,()):
                m=t*d
                J=(m+q*H)//p
                if J>jmax or gcd(H,J)!=1 or m*m>=A*H*H:continue
                alpha=p*J*J-q*H*H
                if gcd(alpha,m)!=d:continue
                g=gcd(alpha,2*m)
                tested+=1
                K=4*H*J*(J-H)*m
                assert K%(g*g)==0 and alpha%g==0
                N=(alpha//g)**2;D=K//(g*g)
                if N>q*D and A*D*D<p*N:
                    assert gcd(N,D)==1
                    out.add(F(N,D))
    return tested,out,hmax,jmax

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--height',type=int,default=0)
    p.add_argument('--roots',nargs=2,type=int);p.add_argument('--shape-file',type=Path)
    p.add_argument('--fast',action='store_true')
    args=p.parse_args()
    if args.roots:todo=[args.roots]
    elif args.shape_file:todo=[tuple(json.loads(ln)) for ln in args.shape_file.open()]
    else:todo=((b,c) for c in range(2,args.height+1) for b in range(1,c) if gcd(b,c)==1)
    if args.fast:enumerate_T=fast_T
    for p,q in todo:
        print(json.dumps(run(p,q),separators=(',',':')),flush=True)
