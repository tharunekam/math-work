"""Compute long Pell units and all reduced norm representatives using block convergents."""
from array import array
from itertools import product
from math import isqrt
from flint import fmpz
from sympy import sqrt_mod
from pell_fibers import combine,records

def product_matrix(terms):
    # Each partial quotient multiplies the convergent matrix by [[t,1],[1,0]].
    chunks=[]
    for start in range(0,len(terms),384):
        a,b,c,d=1,0,0,1
        for t in terms[start:start+384]:a,b,c,d=a*t+b,a,c*t+d,c
        chunks.append(tuple(map(fmpz,(a,b,c,d))))
    while len(chunks)>1:
        out=[]
        for i in range(0,len(chunks)-1,2):
            a,b,c,d=chunks[i];e,f,g,h=chunks[i+1]
            out.append((a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))
        if len(chunks)%2:out.append(chunks[-1])
        chunks=out
    return chunks[0]

def large_unit(D,maxperiod):
    h=isqrt(D);assert h*h!=D
    m=0;q=1;t=h;seq=array('Q')
    for j in range(maxperiod):
        m=q*t-m;q=(D-m*m)//q;t=(h+m)//q;seq.append(t)
        if t==2*h:break
    else:return None
    period=len(seq)
    terms=array('Q',[h])+seq[:-1]
    if period%2:terms=array('Q',[h])+seq+seq[:-1]
    E,_,F,_=product_matrix(terms);assert E*E-D*F*F==1
    return int(E),int(F),period

def long_records(D,k,factors,limit):
    h=isqrt(D)
    if h*h==D:
        yield from records(D,k,factors,limit);return
    tables=[]
    for p,e in factors.items():
        opts=[(1,[0])]
        for j in range(1,e+1):
            m=p**(2*j);roots=list(map(int,sqrt_mod(D,m,all_roots=True)))
            if roots:opts.append((m,roots))
        tables.append(opts)
    vmax=((fmpz(limit)**2-k*k)//D).isqrt()
    for terms in product(*tables):
        M=1;starts=[0]
        for n,roots in terms:
            starts=[combine(s,M,t,n) for s in starts for t in roots];M*=n
        g=k//isqrt(M);bound=vmax//g
        for z in starts:
            P,Q=-z,M;sgn=1
            a,b,c,d=map(fmpz,(1,0,0,1))
            while c<=bound:
                e,f,i,j=1,0,0,1
                for _ in range(512):
                    t=(P+h+int(Q<0))//Q;e,f,i,j=e*t+f,e,i*t+j,i
                    P=t*Q-P;Q=(D-P*P)//Q;sgn=-sgn
                    if Q==sgn:
                        q=c*e+d*i
                        if q>bound:break
                        p=a*e+b*i;u=M*p+z*q
                        if u>0 and g*u<=limit:
                            assert u*u-D*q*q==M
                            yield int(g*u),int(g*q)
                a,b,c,d=a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j
