from math import lcm,comb,isqrt
from pathlib import Path
import json,sys
from sections import K,s,add,neg,seeds
from sympy import divisors


def integers(poly,mult=1):
    if not poly:return [0]
    arr=[0]*(poly.degree()+1)
    for (j,),q in poly.items():
        z=q*mult
        assert z.denominator==1
        arr[j]=int(z)
    return arr


def ev(poly,x):
    h=0
    for c in reversed(poly):h=h*x+c
    return h


def shifted_positive(poly,x):
    sign=1 if poly[-1]>0 else -1
    return all(sign*sum(comb(i,j)*x**(i-j)*poly[i] for i in range(j,len(poly)))>0 for j in range(len(poly)))


def tail_test(D,R,x):
    a=D.copy();b=D.copy()
    for j,c in enumerate(R):a[j]+=c;b[j]-=c
    return all(shifted_positive(poly,x) for poly in (a,b,R))


def certify(t, lower_input=1, lower_output=3, reversed_family=False):
    q,r=divmod(t.numer,t.denom)
    L=lcm(*(c.denominator for c in q.values())) if q else 1
    Q=integers(q,L)
    if not r:
        allowed=[n for n in range(L) if ev(Q,n)%L==0]
        return dict(polynomial=Q,denominator=L,integral_residues=allowed)
    scale=lcm(*(v.denominator for v in t.denom.values()),*(v.denominator for v in (r*L).values()))
    D,R=integers(t.denom,scale),integers(r,L*scale)
    cutoff=1
    while not tail_test(D,R,cutoff):cutoff*=2
    # After this bound D+R,D-R have the sign of D, R is nonzero, and |R|<|D|.
    h=1
    while h<cutoff:
        m=(h+cutoff)//2
        if tail_test(D,R,m):cutoff=m
        else:h=m+1
    tests=range(lower_input,cutoff)
    if cutoff>100000:
        # When D(a)=0, every valid x with D(x)|R(x) has (x-a)|R(a).
        choices=[]
        for root in range(-20,21):
            at=abs(ev(R,root))
            if ev(D,root)==0 and 0<at and at.bit_length()<=72:
                vals={root+d for n in divisors(at) for d in (int(n),-int(n)) if lower_input<=root+d<cutoff}
                choices.append(vals)
        if choices: tests=sorted(set.intersection(*choices))
        elif cutoff>200000:return dict(cutoff=cutoff,pending=True)
    pts=[]
    for x in tests:
        den=ev(D,x)
        if not den:continue
        v,rem=divmod(ev(R,x),den)
        if rem:continue
        k,rr=divmod(v+ev(Q,x),L)
        if rr or k<lower_output:continue
        parameter,mark = (x,k) if reversed_family else (k,x)
        cubic=(1+mark)*(1+mark*parameter)*(1+(parameter-1)**2*mark)
        assert isqrt(cubic)**2==cubic
        pts.append((x,k,isqrt(cubic)))
    return dict(cutoff=cutoff,points=pts,degree=[t.numer.degree(),t.denom.degree()])


def multiples(P,n):
    out={0:None,1:P,-1:neg(P)}
    for i in range(2,n+1):out[i]=add(out[i-1],P);out[-i]=neg(out[i])
    return out

if __name__=='__main__':
    n=int(sys.argv[1]);P,Q=seeds[:2];T=(-1/s,K.zero);assert add(P,seeds[2])==T and add(Q,Q)==neg(add(P,seeds[3]))
    ps=multiples(P,n);qs=multiples(Q,n);seen=set()
    for i in range(n+1):
        for j in range(-n,n+1):
            if i==0 and j<0:continue
            a=add(ps[i],qs[j])
            for e in range(2):
                pt=a if e==0 else add(a,T)
                if pt is None:continue
                x=pt[0]
                if x in seen:continue
                seen.add(x)
                print(json.dumps(dict(i=i,j=j,e=e,**certify(x)),separators=(',',':')),flush=True)
