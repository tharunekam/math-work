"""Exact regression controls for the C35 integral jet construction."""
from fractions import Fraction as Q
from math import gcd
import json
import sympy as sp


def mul(a,b,s):
    c=[0]*s
    for i,x in enumerate(a[:s]):
        for j,y in enumerate(b[:s-i]): c[i+j]+=x*y
    return c


def compose(f,w,s):
    ans=[0]*s; p=[1]+[0]*(s-1)
    for c in f:
        for i in range(s): ans[i]+=c*p[i]
        p=mul(p,w,s)
    return ans


def shifted(k,i):
    p=[1]
    for j in range(1,k+1): p=mul(p,[j-i,1],len(p)+1)
    return p


def inverse(a,s):
    b=[1/a[0]]+[0]*(s-1)
    for j in range(1,s): b[j]=-sum(a[t]*b[j-t] for t in range(1,j+1))/a[0]
    return b


def jets(k,i,j,a,b,s):
    f=[a*v for v in shifted(k,j)]; z=[b*v for v in shifted(k,i)]; A=f[1]
    F=[0,1]+[f[t]*A**(t-2) for t in range(2,k+1)]
    Z=[0]+[z[t]*A**(2*t-2) for t in range(1,k+1)]+[0]*max(0,s-k-1)
    w=[0]*s
    for l in range(1,s): w[l]=Z[l]-compose(F,w,l+1)[l]
    assert compose(F,w,s)==Z[:s]
    # Independent rational Newton iteration on the original, unscaled equation.
    v=[Q(0)]*s; ff=list(map(Q,f)); zz=list(map(Q,z))+[Q(0)]*max(0,s-k-1)
    df=[(t+1)*ff[t+1] for t in range(k)]
    for _ in range(s.bit_length()):
        err=[x-y for x,y in zip(compose(ff,v,s),zz[:s])]
        corr=mul(err,inverse(compose(df,v,s),s),s)
        v=[x-y for x,y in zip(v,corr)]
    assert compose(ff,v,s)==zz[:s]
    assert all(v[l]*A**(2*l-1)==w[l] for l in range(1,s))
    return A,F,Z,w


def toy_nullspace(k,i,j,a,b):
    h=4; s=8
    A,F,Z,w=jets(k,i,j,a,b,s)
    basis=[(u,v) for v in range(min(k,h+1)) for u in range(h-v+1)]
    cols=[]
    for u,v in basis:
        p=[1]+[0]*(s-1)
        for _ in range(v): p=mul(p,w,s)
        cols.append([0]*u+[c*A**(2*u+v) for c in p[:s-u]])
    mat=sp.Matrix(cols).T; vectors=mat.nullspace(); assert vectors
    for vector in vectors:
        den=sp.ilcm(*[q.q for q in vector]); coeff=[int(q*den) for q in vector]
        g={(u,v):c*A**(2*u+v) for (u,v),c in zip(basis,coeff) if c}
        # Eliminate W in the integer truncated ring, not by rational evaluation.
        B={(0,t):F[t] for t in range(1,min(len(F),s)) if F[t]}
        B.update({(t,0):-Z[t] for t in range(1,s) if Z[t]})
        for d in range(1,s):
            for v in range(d,0,-1):
                u=d-v; c=g.get((u,v),0)
                if c:
                    for (x,y),val in B.items():
                        if u+x+v-1+y<s:
                            p=(u+x,v-1+y);g[p]=g.get(p,0)-c*val
        assert not any(g.values())
    return len(vectors)


def main():
    cases=terms=vectors=0
    for k in range(3,11):
        for a,b in [(1,2),(2,3),(3,4)]:
            for i,j in [(1,1),(1,k),(k,1),(k,k),((k+1)//2,(k+2)//2)]:
                s=12; jets(k,i,j,a,b,s);cases+=1;terms+=s-1
        vectors+=toy_nullspace(k,1,k,1,2)
        vectors+=toy_nullspace(k,(k+1)//2,1,2,3)
    dims=0
    for k in range(3,1001):
        for h in [2*k*k,3*k*k,10*k*k,100*k*k]:
            s=k*h-k*k; N=k*(h+1)-k*(k-1)//2
            surplus=N-s; t=(s+surplus-1)//surplus+1
            assert surplus==(k*k+3*k)//2 and 3*k*t<=7*h
            assert Q(h)+Q(7,20*k)<Q(s,1)/Q(k*3-2,3)
            dims+=1
    print(json.dumps(dict(jet_cases=cases,scaled_coefficients=terms,
        toy_integer_jet_quotients=vectors,dimension_and_exponent_controls=dims),sort_keys=True))


if __name__=='__main__': main()
