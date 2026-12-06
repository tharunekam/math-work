"""Exact finite regression for SurvivingHoleShapeFiltration.md; no root certificate."""
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random
from collections import Counter

def sums(xs,k):
    return [sum(x) for x in combinations_with_replacement(xs,k)]

def b3(xs):
    s=sums(xs,3)
    return len(s)==len(set(s))

def gaps(xs):
    return {b-a for a,b in combinations(sorted(set(xs)),2)}

def pairgaps(xs):
    return gaps(sums(xs,2))

def compatible(q,P,second=True):
    return not (gaps(q)&pairgaps(P)) and (not second or not (pairgaps(q)&gaps(P)))

def normalized(xs):
    return tuple(a-xs[0] for a in xs)

def choose(n,k):
    return comb(n,k) if n>=k>=0 else 0

def generate(rng,n):
    row=[0]
    while len(row)<n:
        x=row[-1]+rng.randrange(1,5)
        while not b3(row+[x]): x+=1
        row.append(x)
    return row

def main():
    rng=Random(81041)
    witness=[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]
    rows=[witness,[0,1,4],[0,1,4,13],[0,1,4,13,32]]
    rows=[r for r in rows if b3(r)]
    rows += [generate(rng,rng.randrange(4,11)) for _ in range(52)]
    c=Counter()
    for A in rows:
        assert b3(A)
        dA=gaps(A)
        subsets=[tuple(A[:p]) for p in range(1,len(A)+1)]
        subsets += [tuple(sorted(rng.sample(A,rng.randrange(1,len(A)+1)))) for _ in range(8)]
        for P in subsets:
            K=pairgaps(P); J=gaps(P)
            assert dA&K==J
            c['gap identities']+=1
            pairs=list(combinations_with_replacement(A,2))
            for U,V in combinations(pairs,2):
                su,sv=sum(U),sum(V)
                assert su!=sv
                left=Counter(U)-Counter(V); right=Counter(V)-Counter(U)
                expected=sum(left.values())==sum(right.values())==1 and all(x in P for x in left) and all(x in P for x in right)
                assert (abs(su-sv) in J)==expected
                c['pair cancellation identities']+=1
            for k in range(2,min(5,len(A))+1):
                seen=set()
                for X in combinations(A,k):
                    q=normalized(X)
                    assert q not in seen
                    seen.add(q)
                    expected=len(set(X)&set(P))<=1
                    assert compatible(q,P,True)==compatible(q,P,False)==expected
                    c['shape filtration identities']+=1
        for j in range(1,len(A)+1):
            P=A[:j]; K=pairgaps(P); F=[x-A[j-1] for x in A[j:]]
            assert not (gaps(F)&K)
            for i in range(j-1):
                d=A[j-1]-A[i]
                assert d in K and d not in pairgaps(A[:j-1])
                assert all(h not in K and h+d not in K for h in F)
                c['link checks']+=len(F)+1
    for A in ([0,1,4],[0,1,4,13],*[generate(rng,4) for _ in range(20)]):
        if not b3(A):continue
        H=A[-1]-A[0]; n=len(A)
        if H>85:continue
        for k in range(2,min(4,n)+1):
            shapes=[(0,)+q for q in combinations(range(1,H+1),k-1) if b3((0,)+q)]
            c['catalogue candidate shapes']+=len(shapes)
            for second in (False,True):
                cats=[{q for q in shapes if compatible(q,A[:s],second)} for s in range(1,n+1)]
                for s in range(1,n+1):
                    assert len(cats[s-1])>=choose(n-s,k)+s*choose(n-s,k-1)
                    for t in range(s+1,n+1):
                        assert cats[t-1]<=cats[s-1]
                        assert len(cats[s-1]-cats[t-1])>=sum((j-1)*choose(n-j,k-2) for j in range(s+1,t+1))
                        c['catalogue death inequalities']+=1
                c['catalogue size inequalities']+=n
    for H in range(4,11):
        for k in range(2,4):
            shapes=[(0,)+q for q in combinations(range(1,H+1),k-1) if b3((0,)+q)]
            r=choose(k,2)
            ds=[gaps(q) for q in shapes]
            assert all(len(d)==r for d in ds)
            for E in range(H+1):
                total=sum(sum(d<=set(L) for d in ds) for L in combinations(range(1,H+1),E))
                assert total==len(shapes)*choose(H-r,E-r)
                c['uniform hole expectation identities']+=1
    print('All exact checks passed:',dict(c))

if __name__=='__main__':main()
