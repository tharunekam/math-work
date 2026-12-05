from exact_budget import *
from math import gcd,isqrt
W=tuple(sp.primerange(3,98))

def primitive(qs,m):
    num=den=1
    for S in subsets(qs):
        v=luc(m*prod(S))
        if (len(qs)-len(S))%2:den*=v
        else:num*=v
    n,r=divmod(num,den);assert r==0
    return n

def prime_trial(n):
    if n<2:return False
    if n%2==0:return n==2
    return all(n%d for d in range(3,isqrt(n)+1,2))

def mul_tree(a):
    if not a:return 1
    while len(a)>1:a=[a[i]*a[i+1] if i+1<len(a) else a[i] for i in range(0,len(a),2)]
    return a[0]

def rank_bound(N,D,m,K):
    step=2*m*D; R=N; found=[]
    for j in range(1,K+1):
        for p in (step*j-1,step*j+1):
            if luc(m*D,p)==0 and R%p==0 and prime_trial(p):
                found.append(p)
                while R%p==0:R//=p
    # Wheel admits all remaining eligible primes, and perhaps composites.
    # The product of the k least surviving candidates bounds the product of k distinct primes below.
    bound=R.bit_length()//((step*(K+1)-1).bit_length()-1)+1
    a=[]; j=K
    while len(a)<bound+1:
        j+=1
        for p in (step*j-1,step*j+1):
            if all(p%r for r in W):a.append(p)
    lo,hi=0,bound
    while lo<hi:
        k=(lo+hi+1)//2
        if mul_tree(a[:k])<=R:lo=k
        else:hi=k-1
    assert mul_tree(a[:lo])<=R<mul_tree(a[:lo+1])
    return len(found)+lo,found,lo,R.bit_length()

@lru_cache(None)
def split(qs):
    D=prod(qs); N2=primitive(qs,1); N3=primitive(qs,3);N6,r=divmod(N3,N2);assert r==0
    K=10000 if len(qs)<3 else 1000
    return rank_bound(N2,D,1,K),rank_bound(N6,D,3,K)

def evaluate(qs):
    rows={S:split(S) for S in subsets(qs) if S}
    a={S:Q(r[0][0],prod(S)) for S,r in rows.items()}; b={S:Q(r[1][0],prod(S)) for S,r in rows.items()}
    print('COMPONENT',qs,'one-base',float(sum(a.values())+sum(b.values())),'two-base',float(2*sum(a.values())+sum(b.values())),flush=True)
    for S,r in rows.items():print(S,r,flush=True)
    return a,b

if __name__=='__main__':
    for qs in [(7,11,13,17),(11,13,17,19),(19,23,29,31),(7,23,29,31)]:evaluate(qs)
