"""Compute polynomial abscissas of a specified finite box over Q(t)."""
from functools import lru_cache
import json
import sys
from sympy import QQ
from sympy.polys.fields import field

K,t = field('t', QQ)


def sections(k,l,m,n,root,bound):
    b,c = k*t+l, 1+(t+1)*(k*t+l)
    A,B,C = b*c,b+c+b*c,1+b+c
    f=lambda x:(1+x)*(1+b*x)*(1+c*x)
    def add(P,Q):
        if P is None:return Q
        if Q is None:return P
        x,y=P;u,v=Q
        if x==u and y==-v:return None
        slope=(3*A*x*x+2*B*x+C)/(2*y) if x==u else (v-y)/(u-x)
        w=(slope*slope-B)/A-x-u
        return w,-y+slope*(x-w)
    def neg(P):return None if P is None else (P[0],-P[1])
    S=(K.zero,K.one)
    x=m*t+n
    R=(x,root(x))
    assert R[1]**2==f(x)
    torsion=[None]+[(u,K.zero) for u in (-K.one,-1/b,-1/c)]
    def multiples(P):
        d={0:None,1:P}
        for i in range(2,bound+1):d[i]=add(d[i-1],P)
        d.update({-i:neg(q) for i,q in list(d.items()) if i})
        return d
    ss,rr=multiples(S),multiples(R)
    out={}
    for i in range(bound+1):
        for j in range(0 if not i else -bound,bound+1):
            base=add(ss[i],rr[j])
            for h,T in enumerate(torsion):
                P=add(base,T)
                if P is None:continue
                x,y=P
                if x and x.denom.degree()>0:continue
                assert y*y==f(x)
                out.setdefault(str(x),[]).append([i,j,h])
    return {'k':k,'l':l,'m':m,'n':n,'coefficient_bound':bound,'polynomials':out}


if __name__=='__main__':
    H=int(sys.argv[1]);out=sys.argv[2]
    cases=[(12,7,4,1,lambda x:(1+x)*(1+3*x)*(1+x/2)),
           (18,11,9,4,lambda x:(1+x)*(1+2*x)*(1+x/3))]
    for s in range(1,5):
        for e in (-1,1):
            n=s*s-e*s
            if s==1 and e==1:continue
            cases.append((4*s*s,4*(n+1),s*s,n,
                          lambda x,s=s,e=e:(1+x)*(1+2*x)*(1+2*e*x/s)))
    with open(out,'w') as fp:
        for k,l,m,n,root in cases:
            info=sections(k,l,m,n,root,H)
            print(json.dumps(info,separators=(',',':')),file=fp,flush=True)
            print(k,l,info['polynomials'],flush=True)
