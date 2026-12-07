"""Exact regression for the occupied-site interval Hall and weighted cut bounds."""
from itertools import combinations, combinations_with_replacement, product
from bisect import bisect_right, bisect_left
from random import Random
from collections import Counter

rng = Random(4807)
counts = Counter()

def b3(row):
    vals = [sum(t) for t in combinations_with_replacement(row, 3)]
    return len(vals) == len(set(vals))

def make_row(n):
    row = [0]
    while len(row) < n:
        x = row[-1] + rng.randint(1, 25)
        while not b3(row + [x]):
            x += 1
        row.append(x)
    return row

def occupied(P):
    vals = list(P) + [x+y-z for z in P for x,y in combinations_with_replacement([a for a in P if a != z],2)]
    assert len(vals) == len(set(vals))
    return sorted(vals)

def interval(lo,hi,O):
    a=lo-bisect_left(O,lo)
    b=hi-bisect_right(O,hi)
    return (a,b) if a<=b else None

def windows(P,hs,O):
    return [interval(a,b,O) for p in P for h in hs for a,b in [(p+1,p+h),(p-h,p-1)]]

def interval_hall(W):
    if None in W: return False
    for a in {x for x,y in W}:
        for b in {y for x,y in W}:
            if a<=b:
                counts['hall_cells'] += 1
                if sum(a<=x and y<=b for x,y in W)>b-a+1: return False
    return True

def greedy_match(W):
    if None in W: return False
    used=set()
    for a,b in sorted(W,key=lambda t:t[1]):
        x=a
        while x in used: x+=1
        if x>b: return False
        used.add(x)
    return True

def kappa(W):
    if None in W:return 0
    ans=min(b-a+1 for a,b in W)
    for a in {x for x,y in W}:
        for b in {y for x,y in W}:
            n=sum(a<=x and y<=b for x,y in W)
            if a<=b and n:
                ans=min(ans,(b-a+1)//n)
                counts['kappa_cells']+=1
    return ans

def quantile(P,O,j):
    lo,hi=0,1
    while kappa(windows(P,[hi],O))<j: hi*=2
    while hi-lo>1:
        mid=(hi+lo)//2
        if kappa(windows(P,[mid],O))>=j:hi=mid
        else:lo=mid
    return hi

rows=[[0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]]
rows += [make_row(rng.randint(8,16)) for _ in range(49)]
for row in rows:
    assert b3(row)
    counts['rows']+=1
    for _ in range(8):
        P=sorted(rng.sample(row,rng.randint(1,min(5,len(row)-4))))
        T=[x for x in row if x not in P]
        O=occupied(P)
        assert len(O)==len(P)*(1+len(P)*(len(P)-1)//2)
        counts['old_ledger_labels']+=len(O)
        pairs=list(combinations(T,2)); rng.shuffle(pairs)
        gaps=sorted(b-a for a,b in pairs[:rng.randint(1,min(10,len(pairs)))])
        L=[p+s*d for p,d,s in product(P,gaps,[-1,1])]
        assert len(L)==len(set(L)) and not set(L)&set(O)
        counts['new_signed_labels']+=len(L)
        for p,h in product(P,[1,2,3,10,30,100]):
            for a,b in [(p+1,p+h),(p-h,p-1)]:
                actual=[x-bisect_right(O,x) for x in range(a,b+1) if x not in O]
                W=interval(a,b,O)
                assert actual==([] if W is None else list(range(W[0],W[1]+1)))
                counts['compressed_intervals']+=1
        W=windows(P,gaps,O)
        assert interval_hall(W) and greedy_match(W)
        counts['actual_deadline_vectors']+=1
        qs=[quantile(P,O,j) for j in range(1,len(gaps)+1)]
        for j,(q,d) in enumerate(zip(qs,gaps),1):
            assert j<=q<=d
            assert kappa(windows(P,[q],O))>=j
            if q>1: assert kappa(windows(P,[q-1],O))<j
            for t in range(1,len(P)+1):
                for S in combinations(P,t):
                    assert 2*q>=t*(2*j+1)-(S[-1]-S[0])-1
                    counts['hull_quantile_checks']+=1
            counts['quantiles']+=1
        for h in [1,2,3,5,10,20,50,100]:
            W=windows(P,[h],O); k=kappa(W)
            assert greedy_match(W*k)
            assert not greedy_match(W*(k+1))
            counts['uniform_matching_checks']+=2
        for _ in range(4):
            hs=sorted(rng.randint(1,max(gaps)+2) for _ in gaps)
            W=windows(P,hs,O)
            assert interval_hall(W)==greedy_match(W)
            counts['arbitrary_deadline_vectors']+=1
        m=rng.randint(2,min(4,len(T)))
        K=rng.randint(1,len(T)//m)
        copies=[T[c*m:(c+1)*m] for c in range(K)]
        v={(a,b):rng.randint(0,4) for a,b in combinations(range(m),2)}
        w=[sum(z for (a,b),z in v.items() if a<=i<b)+rng.randint(0,3) for i in range(m-1)]
        weights=[]; ds=[]; budgets=[]
        for X in copies:
            cost=sum(z*(X[b]-X[a]) for (a,b),z in v.items())
            budget=sum(w[i]*(X[i+1]-X[i]) for i in range(m-1))
            assert cost<=budget
            budgets.append(budget)
            for (a,b),z in v.items():
                if z: weights.append(z);ds.append(X[b]-X[a])
        assert len(ds)==len(set(ds))
        q=[quantile(P,O,j) for j in range(1,len(ds)+1)]
        lower=sum(z*a for z,a in zip(sorted(weights,reverse=True),q))
        assert lower<=sum(z*d for z,d in zip(weights,ds))<=sum(budgets)<=K*max(budgets)
        counts['weighted_cut_checks']+=1
        D=max(1,max((P[t-1]-P[0]+t**3-1)//t**3 for t in range(1,len(P)+1)))
        for r,x in enumerate(q,1):
            if r<=3*D*len(P)**2:
                assert 27*D*x*x>=r**3
            else:
                assert 3*x>=2*len(P)*r
            counts['critical_quantile_checks']+=1
for _ in range(1500):
    W=[]
    for j in range(rng.randint(1,12)):
        a=rng.randint(-10,10);b=a+rng.randint(0,8)
        W.append((a,b))
    assert interval_hall(W)==greedy_match(W)
    counts['generic_hall_vectors']+=1
print(dict(sorted(counts.items())))
P=[0,4]; O=occupied(P)
assert kappa(windows(P,[3],O))==1
for size in [1,2]:
    for S in combinations(P,size):
        a,b=S[0]-3,S[-1]+3
        assert b-a+1-(bisect_right(O,b)-bisect_left(O,a))>=4*size
assert all(kappa(windows(P,[h],O))>=j for j,h in enumerate([1,5,6],1))
W=windows(P,[1,5,6],O)
assert sum(-2<=a and b<=2 for a,b in W)==6
assert not interval_hall(W) and not greedy_match(W)
print('Both strict separation examples passed.')
