"""Independent exact verification: Lucas doubling, direct divisor tests, recurrence orbit histograms,
 and all-event-subset independence polynomials by integer subset zeta transform."""
import json
from itertools import combinations, groupby
from functools import lru_cache
from math import prod,isqrt
from fractions import Fraction as F

@lru_cache(None)
def luc(n):
    a,b=2,1; sign=1
    for bit in bin(n)[2:]:
        c=a*a-2*sign; d=a*b-sign; e=b*b+2*sign
        if bit=='0':a,b,sign=c,d,1
        else:a,b,sign=d,e,-1
    return a

def prime(p):
    if p<2:return False
    if p%2==0:return p==2
    return all(p%d for d in range(3,isqrt(p)+1,2))

W=[p for p in range(3,98) if prime(p)]
def subsets(qs):return [S for k in range(len(qs)+1) for S in combinations(qs,k)]

def primitive(qs,m):
    pos=[];neg=[]
    for S in subsets(qs):
        (neg if (len(qs)-len(S))%2 else pos).append(luc(m*prod(S)))
    z,r=divmod(prod(pos),prod(neg));assert not r
    return z

def verify_rank(N,D,m,K,row):
    k,found,unknown,bits=row;step=2*m*D
    actual=[]
    for j in range(1,K+1):
        for p in (step*j-1,step*j+1):
            if N%p==0 and prime(p):actual.append(p)
    assert actual==found,(D,m,actual,found)
    R=N
    for p in found:
        while R%p==0:R//=p
    assert R.bit_length()==bits and k==len(found)+unknown
    survivors=[];j=K
    while len(survivors)<=unknown:
        j+=1
        for p in (step*j-1,step*j+1):
            if all(p%r for r in W):survivors.append(p)
    # independent chunked multiplication
    z=prod(prod(survivors[i:min(i+256,unknown)]) for i in range(0,unknown,256))
    assert z<=R<z*survivors[unknown]

# generic 2x2 matrix product mod p

def mul(A,B,p):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)

def ident(n,p):
    A=(1,0,0,1);B=(1,1,1,0)
    while n:
        if n&1:A=mul(A,B,p)
        B=mul(B,B,p);n//=2
    return A==(1,0,0,1)

def orbit(n,D,p):
    a,b=0,1
    for _ in range(n):a,b=b,(a+b)%p
    v=[]
    for _ in range(D):
        v.append(a);a,b=(5*a+8*b)%p,(8*a+13*b)%p
    return v

@lru_cache(None)
def hits(p,D,s,t):
    if D>1000:return D
    A=orbit(s,D,p); B=[x*x%p for x in orbit(t,D,p)];assert len(set(A))==D
    # sort then count runs, independent of generator's Counter
    return max(sum(1 for _ in g) for _,g in groupby(sorted((x+y)%p for x in A for y in B)))

if __name__=='__main__':
    rs=json.load(open('support_receipts.json')); expected={}
    for row in rs:
        S=tuple(row['support']);D=prod(S);N2=primitive(S,1);N3=primitive(S,3);N6,r=divmod(N3,N2);assert not r
        K=10000 if len(S)<3 else 1000
        for m,N,rank in zip((1,3),(N2,N6),row['ranks']):verify_rank(N,D,m,K,rank)
        for s,t in [(2,0),(4,0),(2,2),(4,2)]:
            out=[]
            for m,rank in zip((1,3),row['ranks']):
                k,found,u,bits=rank;T=2*m*D;actual=[]
                for p in found:
                    if ident(T,p) and all(not ident(T//q,p) for q in (2,*S,*((3,) if m==3 else ()))):
                        actual.append([p,hits(p,D,s,t)])
                val=F(u,D)+sum((F(h,D*D) for p,h in actual),F(0));out.append([str(val),actual])
            assert out==row['costs'][str((s,t))]
            expected[S,s,t]=sum(F(x[0]) for x in out)
    print('PASS independent support verification:',len(rs),'supports;',2*len(rs),'rank bounds;',4*len(rs),'incidence profiles',flush=True)
    data=json.load(open('census.json')); mins=[];total=0
    for r in data:
        qs=tuple(r['qs']);s,t=r['s'],r['t'];ss=subsets(qs)[1:];weights=[expected[S,s,t] for S in ss];assert weights==[F(x) for x in r['weights']]
        scale=prod(qs)**2;sup=[sum(1<<qs.index(q) for q in S) for S in ss];n=len(sup);v=[0]*(1<<n)
        def rec(start,used,mask,weight):
            z=scale*weight;assert z.denominator==1;v[mask]=z.numerator
            for i in range(start,n):
                if not used&sup[i]:rec(i+1,used|sup[i],mask|(1<<i),-weight*weights[i])
        rec(0,0,0,F(1))
        for i in range(n):
            h=1<<i
            for start in range(0,1<<n,2*h):
                for j in range(start+h,start+2*h):v[j]+=v[j-h]
        assert min(v)>0 and F(v[-1],scale)==F(r['full']) and r['positive']
        mins.append((F(min(v),scale),qs,(s,t)));total+=len(v)
    print('PASS all event subsets:',total,'polynomials;',len(data),'component/base cases')
    print('Minimum lower bound:',min(mins))
