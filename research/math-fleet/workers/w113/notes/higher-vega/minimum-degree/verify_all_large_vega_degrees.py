"""Exact block-order certificates on all original Vega hosts of index at least four."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json
import numpy as np
from vega_signed_inverse import vega_dual, boundary_rays
from verify_degree_threshold import original_rows

PRICE = 100000
SCORE = 1000000
FIRST = 20


def raw_data(i, mu, nu, compact):
    live, mass, dual, pairs = vega_dual(i,mu,nu)
    def tracked(v):
        return v>=3*i-1 or v%i<=7 or v%i>=i-5
    def label(v):
        if v>=3*i-1:
            return ('ring-or-tip',v-(3*i-1))
        j,r=divmod(v,i)
        return ('core',j,r if r<=7 else r-i)
    keys=[];raw=[]
    for b in boundary_rays(dual,pairs):
        nz=[(j,a) for j,a in enumerate(b) if a]
        if compact and not all(tracked(live[j]) for j,a in nz):
            continue
        keys.append(tuple((label(live[j]),a) for j,a in nz))
        raw.append([sum(row[j]*a for j,a in nz) for row in dual])
    R=np.array(raw,dtype=np.int64)
    assert R.min()>=0 and int(R.max())<8*i
    rows=original_rows(i)
    A=np.array([[int(rows[v]>>u&1) for u in live] for v in live],dtype=np.int64)
    g=np.array([v//i if v<3*i-1 else 3+v-(3*i-1) for v in live])
    groups=sorted(set(g.tolist()));idx=[np.flatnonzero(g==h) for h in groups]
    G=np.stack([R[:,a].sum(axis=1) for a in idx],axis=1)
    Z=G.sum(axis=1)
    matrices={}
    for h,a in enumerate(idx):
        for k,b in enumerate(idx):
            sub=A[np.ix_(a,b)]
            if sub.any():
                matrices[h,k]=(R[:,a]@sub)@R[:,b].T
    return keys,groups,G,Z,matrices


def rounded_fractions(G0,G1,order,x):
    if x is None:
        g=G0;leading=G1
    else:
        g=G0+x*G1;leading=np.zeros_like(G1)
    n,m=g.shape
    out=np.zeros((n,m),dtype=np.int64)
    rem=g.sum(axis=1);drem=leading.sum(axis=1)
    for k in order:
        den=2*g[:,k];dden=2*leading[:,k]
        for j in range(n):
            if dden[j]>0:
                a,b=int(drem[j]),int(dden[j])
            elif den[j]<=0:
                continue
            elif drem[j]!=0:
                out[j,k]=PRICE if drem[j]>0 else 0
                continue
            else:
                a,b=int(rem[j]),int(den[j])
            out[j,k]=max(0,min(PRICE,(PRICE*a+b-1)//b))
        rem=rem-den;drem=drem-dden
    return out


def quadratic_controls(coeff,left,right):
    c0,c1,c2=coeff
    left_value=c0+left*(c1+left*c2)
    if right==left:
        return [left_value]
    if right is None:
        return [left_value,c1+2*left*c2,c2]
    return [left_value,2*c0+(left+right)*c1+2*left*right*c2,
            c0+right*(c1+right*c2)]


def quadratic(samples):
    a,b,c=samples
    curvature=c-2*b+a
    return (2*a,2*(b-a)-curvature,curvature)


def check_cell(G0,G1,Zcoef,P,orders,left,right):
    N=sum(n for n,_ in orders)
    assert 0<N<=2000000
    ceiling={}
    for n,o in orders:
        f=rounded_fractions(G0,G1,o,left)
        if left!=right:
            f=np.maximum(f,rounded_fractions(G0,G1,o,right))
        for h,k in P:
            term=n*f[:,h,None]*f[None,:,k]
            if (h,k) in ceiling:ceiling[h,k]+=term
            else:ceiling[h,k]=term
    factor=(PRICE*PRICE//SCORE)*N
    upper=[np.zeros_like(Zcoef[0]) for _ in range(3)]
    for hk,coef in P.items():
        price=(ceiling[hk]+factor-1)//factor
        for degree in range(3):
            upper[degree]+=price*coef[degree]
    # Independent bounds for signed int64. Input raw data use i<=23, so entries and
    # affine/quadratic source coefficients have already been bounded below.
    leftmax=max(left,0 if right is None else right)
    bound=2*(1+leftmax)**2
    assert bound*max(int(np.abs(c).max()) for c in upper)*25 < 2**63
    assert bound*max(int(np.abs(c).max()) for c in Zcoef)*SCORE < 2**63
    nums=quadratic_controls(upper,left,right)
    dens=quadratic_controls(Zcoef,left,right)
    tests=0;worst=Fraction(0)
    for num,den in zip(nums,dens):
        assert den.min()>=0
        if np.any(25*num>den*SCORE) or np.any((25*num==den*SCORE)&(den>0)):
            return None
        for a,b in zip(num.ravel(),den.ravel()):
            if b and int(a)*worst.denominator>2*SCORE*int(b)*worst.numerator:
                worst=Fraction(int(a),2*SCORE*int(b))
        tests+=len(den)*(len(den)+1)//2
    return tests,worst


def replay_case(mu,nu,mixture):
    orders=None;small=0;worst=Fraction(0)
    for i in range(4,FIRST):
        keys,groups,G,Z,B=raw_data(i,mu,nu,False)
        assert all(sorted(o)==groups and n>0 for n,o in mixture)
        orders=[(n,[groups.index(x) for x in o]) for n,o in mixture]
        zeros=np.zeros_like(G);z=2*np.outer(Z,Z);b0=np.zeros_like(z)
        P={k:(2*V,b0,b0) for k,V in B.items()}
        assert all(int(np.max(a[0]))<1000000 for a in P.values())
        result=check_cell(G,zeros,(z,b0,b0),P,orders,0,0)
        assert result is not None,(mu,nu,i)
        small+=result[0];worst=max(worst,result[1])
    raw=[raw_data(i,mu,nu,True) for i in range(FIRST,FIRST+4)]
    assert all(v[:2]==raw[0][:2] for v in raw)
    G=raw[0][2];step=raw[1][2]-G
    assert all(np.array_equal(v[2],G+j*step) for j,v in enumerate(raw))
    assert step.min()>=0 and np.all((G>0)|(step==0))
    P={k:quadratic([v[4][k] for v in raw[:3]]) for k in raw[0][4]}
    for k,(a,b,c) in P.items():
        assert np.array_equal(a+3*b+9*c,2*raw[3][4][k])
        assert max(int(np.abs(x).max()) for x in (a,b,c))<1000000
    Zcoef=quadratic([np.outer(v[3],v[3]) for v in raw[:3]])
    pending=[(0,None)];accepted=[];tests=0
    while pending:
        left,right=pending.pop()
        result=check_cell(G,step,Zcoef,P,orders,left,right)
        if result is None:
            if right is None:
                mid=max(1,2*left)
            else:
                assert right-left>=2,(mu,nu,left,right,'no interval margin')
                mid=(left+right)//2
            assert mid<8192
            pending.extend([(mid,right),(left,mid)])
        else:
            accepted.append([FIRST+left,None if right is None else FIRST+right])
            tests+=result[0];worst=max(worst,result[1])
    return dict(mu=mu,nu=nu,orders=len(orders),tracked_vertices=len(raw[0][0]),
                finite_mixed_tests=small,tail_mixed_controls=tests,intervals=accepted,
                maximum_rational_upper_bound=str(worst))


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('packet',type=Path);p.add_argument('--case',type=int,choices=range(4))
    args=p.parse_args();doc=json.loads(args.packet.read_bytes());result=[]
    assert sorted((d['mu'],d['nu']) for d in doc['cases'])==list(product(range(2),repeat=2))
    for d in doc['cases']:
        if args.case is not None and args.case!=2*d['mu']+d['nu']:continue
        result.append(replay_case(d['mu'],d['nu'],d['mixture']))
    print(json.dumps(result,sort_keys=True))


if __name__=='__main__':
    main()
