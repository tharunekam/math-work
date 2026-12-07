import json
from math import gcd, isqrt, prod, lcm

def tau(n):
    assert n>0
    v=1; p=2
    while p*p<=n:
        e=0
        while n%p==0: n//=p; e+=1
        v*=e+1
        p+=1 if p==2 else 2
    return v*(2 if n>1 else 1)

def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))

def paired(n,L):
    cutoff=2*tau(L)-3
    bad=[]; ties=[]
    for j in range(1,cutoff+1):
        v=2*tau(gcd(n-j,L))
        if v>j+2: bad.append(j)
        if v==j+2: ties.append(j)
    assert not bad
    return {"modulus":str(L),"residue":str(n%L),"cutoff":cutoff,"ties":ties}

budget=[[a,b,c] for a in range(1,13) for b in range(1,13) for c in range(2,14) if (a+1)*(b+1)*c<=13]
assert budget==[[1,1,2],[1,1,3],[1,2,2],[2,1,2]]
for a in range(1,13):
    for b in range(1,13):
        if (a+1)*(b+1)<=13:
            assert a+b<=6
            if a%2==0: assert a+b<=5
for u in range(2,20001):
    c=tau(u)
    assert (c<=3)==(prime(u) or (isqrt(u)**2==u and prime(isqrt(u))))
mods=[3,5,7,8,13]
square_table={str(m):[l for l in range(1,m) if gcd(l,m)==1 and any((11*l*p*p+11)%m==0 for p in range(1,m) if gcd(p,m)==1)] for m in mods}
assert square_table=={'8':[7],'3':[2],'5':[1,4],'7':[3,5,6],'13':[1,3,4,9,10,12]}
W=360360
l=307141277; period=465585120; L=lcm(W,64,17,19)
assert prime(l) and gcd(l,period)==1
assert all(period%m==0 for m in [32,9,5,7,11,13,17,19,6,4,10,12,16,18])
n=(13*pow(2,l-1,L)+2*l-2)%L
assert (L,n)==(931170240,508467960) and n%W==0 and n%64==56 and n%17==0 and n%19==11
first=paired(n,L)
# CRT residue with W and l; avoid giant endpoints.
nw=W*(11*pow(W,-1,l)%l)
first_ell=paired(nw,W*l)
assert 13*2**28>(11*31*29)**2 and 13*2**16>121*17**3 and 13*30**16>11*17**5
l=88919; e=l-1; assert prime(l)
a,M=22056752936200711,44400317789037210
b,N=22000214058509619661,42668705395264758810
p=278012446430098172521
assert M==2*3*5*7*121*13*17*l*l and N==M*961
assert gcd(a,M)==gcd(b,N)==1 and b%M==a and b%961==903 and p%N==b
assert [a%m for m in [2,3,5,7,121,13,17,l*l]]==[1,1,1,1,25,1,1,3745001524]
factors=[2,3,5,7,13,17,43,997,l,392857]
assert all(prime(t) for t in factors) and 4*prod(factors)==p-1
assert pow(29,p-1,p)==1 and all(gcd(pow(29,(p-1)//t,p)-1,p)==1 for t in factors)
def xmod(m):return (13*pow(30*p,e,m)+2*l**4-13)%m
M0=lcm(W,64,17); LL=M0*l
assert M0==49008960 and (xmod(M0)+11)%M0==0 and xmod(121)==11*l%121 and xmod(l*l)==11*l and xmod(961)==31
res=(xmod(LL)+11)%LL
second=paired(res,LL)
qmods=[64,9,5,7,11,13,17,l]
qres=[]
for m in qmods:
    x=xmod(11*l*m)
    assert x%(11*l)==0
    q=x//(11*l)
    assert gcd(q,m)==1 and any(t*t%m==q for t in range(m))
    qres.append(q)
assert qres==[25,1,1,4,1,1,15,1]
print(json.dumps({'budget':budget,'count_classification_checked':19999,'square_table':square_table,'prime_half':first,'prime_half_exponent_sieve':first_ell,'square_local':second,'square_residues':qres,'exact_31_valuation':1,'prime_seeds':[str(307141277),str(l),str(p)],'lucas_base':29},separators=(',',':')))
