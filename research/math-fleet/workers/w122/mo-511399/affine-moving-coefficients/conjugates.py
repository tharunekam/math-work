"""Recover all low-degree conjugate chord pairs at a specified list of traces."""
from itertools import combinations_with_replacement, product
import json
import sys
from sympy import QQ
from sympy.polys.fields import field

K,t=field('t',QQ)

def degree(x):
    return -1000 if not x else x.degree()

def polyle(x,d):
    return not x or x.denom.degree()==0 and x.numer.degree()<=d

def crt_slopes(A,M0):
    P,D=M0.numer,M0.denom
    modulus=A.numer*D**2
    _, factors=modulus.factor_list()
    pieces=[p**e for p,e in factors]
    ans=set()
    for signs in product((-1,1),repeat=len(pieces)):
        rem=P.ring.zero
        for s,mod in zip(signs,pieces):
            co=modulus.exquo(mod)
            inv,_,unit=co.gcdex(mod)
            assert unit.degree()==0
            rem+=s*P*co*inv
        rem=rem.rem(modulus)
        # If deg(P) is above the generic square-root ceiling, choose the
        # polynomial part to match P or -P at infinity. A nonzero change
        # of degree at least deg(modulus) would exceed the degree bound.
        for sign in (-1,1):
            h=sign*P
            cand=h+(rem-h).rem(modulus)
            for p in (cand,rem):
                m=K(p)/K(D)
                if polyle((m*m-M0*M0)/A,1):ans.add(m)
    return ans

def family(k,l,m,n,Ry):
    b=k*t+l;c=1+(t+1)*b;A=b*c;B=b+c+A;C=1+b+c
    f=lambda x:(1+x)*(1+b*x)*(1+c*x)
    u=m*t+n
    seeds=[('S',K.zero,K.one),('T',t,(1+t)*(1+b*t)),('R',u,Ry(u))]
    assert all(y*y==f(x) for _,x,y in seeds)
    out={};ntrace=nline=0
    for (i,p,v),(j,q,w) in combinations_with_replacement(seeds,2):
        for s in ((1,) if p==q else (1,-1)):
            w0=s*w
            M0=(3*A*p*p+2*B*p+C)/(2*v) if p==q else (w0-v)/(q-p)
            N0=v-M0*p
            z=(M0*M0-B)/A-p-q
            W=M0*z+N0
            assert W*W==f(z)
            ntrace+=1
            for M in crt_slopes(A,M0):
                N=W-M*z
                U=(M*M-B)/A-z
                V=(N*N-1)/(A*z) if z else (C-2*M*N)/A
                nline+=1
                if not polyle(U,1) or not polyle(V,2):continue
                delta=U*U-4*V
                if not delta or delta.numer.LC<=0 or not U or U.numer.LC/U.denom.LC<=0:continue
                if not V or V.numer.LC/V.denom.LC<=0:continue
                fr,fs=delta.numer.factor_list()
                if all(e%2==0 for _,e in fs):continue
                # Every root of X^2-U X+V gives ordinate M X+N.
                assert -A*(U+z)==B-M*M
                assert A*(V+z*U)==C-2*M*N
                assert -A*z*V==1-N*N
                pair=(str(U),str(V),str(delta))
                out.setdefault(pair,[]).append([i,j,s,str(M),str(N)])
    return {'family':[k,l,m,n],'traces':ntrace,'checked_lines':nline,
            'positive_quadratic_pairs':[[*pair,deriv] for pair,deriv in out.items()]}

def families(bound):
    yield 12,7,4,1,lambda x:(1+x)*(1+3*x)*(1+x/2)
    yield 18,11,9,4,lambda x:(1+x)*(1+2*x)*(1+x/3)
    for s in range(1,bound+1):
        for e in (-1,1):
            if (s,e)==(1,1):continue
            n=s*s-e*s
            yield 4*s*s,4*(n+1),s*s,n,lambda x,s=s,e=e:(1+x)*(1+2*x)*(1+2*e*x/s)

if __name__=='__main__':
    with open(sys.argv[2],'w') as f:
        for args in families(int(sys.argv[1])):
            r=family(*args)
            print(json.dumps(r,separators=(',',':')),file=f,flush=True)
            print(r['family'],r['checked_lines'],[v[:2] for v in r['positive_quadratic_pairs']],flush=True)
