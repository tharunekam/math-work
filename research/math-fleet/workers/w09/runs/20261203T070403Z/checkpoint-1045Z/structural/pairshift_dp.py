"""Exact coefficient DP for the two-chain pair-derivative sufficient condition.

Variables: z,u,v,w_1,...,w_(n-3). Original inputs are z, z+u,
z+u+v, and z+w_1+...+w_j. All arithmetic is integer. No expansion
or floating-point sign inference is used.
"""
from functools import lru_cache
from math import comb
import argparse,json,random,time


def C(a,b):
    return comb(a,b) if 0<=b<=a else 0


@lru_cache(None)
def pair_factor(n,K,p,q):
    return C(n*K-q,p)*sum(comb(K,l)*C(n*l,q) for l in range(K+1))


def lhs_chain(n,m,beta):
    # B[L] is the selected coefficient in the L-th power of a sum of
    # n-th powers of the chain's linear forms. Root z is not selected.
    B=[1]+[0]*m
    higher=0
    for b in reversed(beta):
        B=[C(n*L-higher,b)*sum(comb(L,K)*B[K] for K in range(L+1))
           for L in range(m+1)]
        higher+=b
    return B


def rhs_chain(n,low,beta):
    B=[1]
    higher=0
    length=0
    for b in reversed(beta):
        length+=1
        B=[C(low*length+2*n*c-higher,b)*
           ((B[c] if c<len(B) else 0)+(B[c-1] if c else 0))
           for c in range(length+1)]
        higher+=b
    return B


def original_coefficient(n,p,q,beta):
    """Coefficient of H, scaled by 2^n*n^(2n-2), with root exponent forced."""
    beta=tuple(beta)
    assert len(beta)==n-3
    m=2*n-2
    if p<0 or q<0 or p+q+sum(beta)>n*m:return 0
    B=lhs_chain(n,m,beta)
    left=0
    for K in range(m+1):
        pair=pair_factor(n,K,p,q)
        if not pair:continue
        left+=comb(m,K)*pair*sum(comb(m-K,L)*B[L] for L in range(m-K+1))
    right=0
    for s in range(n):
        low=2*(n-1-s)
        other=rhs_chain(n,low,beta)
        pair=[0,0,0]
        for a in range(2):
            for b in range(2):
                ea,eb=low+2*n*a,low+2*n*b
                pair[a+b]+=C(eb,q)*C(ea+eb-q,p)
        mass=0
        for j,w in enumerate(pair):
            for rootbit in range(2):
                c=s-j-rootbit
                if 0<=c<len(other):mass+=w*other[c]
        right+=(2 if s==0 else 1)*mass
    return 2**n*left-n**m*right


def quotient_coefficient(n,exponents):
    z,p,q,*beta=exponents
    assert sum(exponents)==n*(2*n-2)-2
    return (2*(q+2)*original_coefficient(n,p,q+2,beta)
            -(p+1)*original_coefficient(n,p+1,q+1,beta))


def validate(n):
    from pairshift import polynomial
    names,Q=polynomial(n,True)
    terms=list(Q.items())
    if n<=4:sample=terms
    else:
        rng=random.Random(121687+n)
        sample=rng.sample(terms,min(len(terms),200))
    for powers,value in sample:
        got=quotient_coefficient(n,powers)
        assert got==value,(n,powers,got,value)
    return {'n':n,'validation':'symbolic quotient identity vs branch-prefix DP',
            'sample_coefficients':len(sample),'passed':True}


def random_profile(n,rng):
    D=n*(2*n-2)-2
    # Include broad interior, sparse, and near-boundary profiles.
    mode=rng.randrange(4)
    if mode==0:
        cuts=sorted(rng.randrange(D+1) for _ in range(n-1))
        return tuple(b-a for a,b in zip([0]+cuts,cuts+[D]))
    if mode==1:
        ex=[0]*n
        k=rng.randrange(2,min(n,6)+1)
        selected=rng.sample(range(n),k)
        cuts=sorted(rng.randrange(D+1) for _ in range(k-1))
        for i,v in zip(selected,(b-a for a,b in zip([0]+cuts,cuts+[D]))):ex[i]=v
        return tuple(ex)
    if mode==2:
        tail=rng.randrange(2,min(D,4*n)+1)
        cuts=sorted(rng.randrange(tail+1) for _ in range(n-2))
        return (D-tail,)+tuple(b-a for a,b in zip([0]+cuts,cuts+[tail]))
    ex=[D//n]*n
    for i in range(D%n):ex[i]+=1
    for _ in range(n):
        a,b=rng.sample(range(n),2)
        take=rng.randrange(ex[a]+1)
        ex[a]-=take;ex[b]+=take
    return tuple(ex)


def search(n,count,seed=121687):
    start=time.monotonic();rng=random.Random(seed+n);negative=[];zero=0
    for i in range(count):
        ex=random_profile(n,rng)
        c=quotient_coefficient(n,ex)
        if c<0:
            negative.append({'exponents':ex,'coefficient':str(c)})
            break
        zero+=int(c==0)
    return {'n':n,'checked':i+1,'negative':negative,'zero':zero,
            'seconds':round(time.monotonic()-start,3),'seed':seed+n}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n',nargs='+',type=int)
    p.add_argument('--validate',action='store_true')
    p.add_argument('--count',type=int,default=100)
    args=p.parse_args()
    for n in args.n:
        print(json.dumps(validate(n) if args.validate else search(n,args.count)),flush=True)
