import itertools as it
import json
import math
import random
from collections import Counter
from fractions import Fraction as F

rng = random.Random(7119061559)
counts = Counter()

def check(test, name):
    assert test, name
    counts[name] += 1

def bad_prob(L, remain, hits):
    if hits >= 2:
        return F(0)
    p = F(6, L)
    result = (1-p)**remain
    if hits == 0 and remain:
        result += remain*p*(1-p)**(remain-1)
    return result

def certificate(groups, H, R):
    B = R.bit_length()
    m = sum(r for r, U in groups)
    U = set().union(*(U for r, U in groups))
    s = len(U)
    assert s < m and all(len(V) >= H*r for r, V in groups)
    bins = [[(r,V) for r,V in groups if r.bit_length()-1 == j] for j in range(B)]
    j = max(range(B), key=lambda j: sum(r for r,V in bins[j]))
    chosen = bins[j]
    g = len(chosen)
    r0 = 2**j
    L = H*r0
    p = F(6,L)
    check(B*sum(r for r,V in chosen) >= m and s < 2*B*r0*g, 'bin_mass')
    check(2*B*g > H, 'group_floor')
    sites = sorted(U)
    memberships = [[i for i,(r,V) in enumerate(chosen) if x in V] for x in sites]
    remain = [len(V) for r,V in chosen]
    hits = [0]*g
    size = 0
    def cost(remaining_sites):
        return H*(size+p*remaining_sites)+48*B*sum(bad_prob(L,v,w) for v,w in zip(remain,hits))
    expected = cost(len(sites))
    check(expected < 18*B*g, 'initial_expectations')
    for index, ids in enumerate(memberships):
        left = len(sites)-index-1
        old = cost(left+1)
        for i in ids: remain[i] -= 1
        c0 = cost(left)
        for i in ids: hits[i] += 1
        size += 1
        c1 = cost(left)
        check(old == (1-p)*c0+p*c1, 'conditional_expectation')
        if c0 < c1 and p < 1:
            for i in ids: hits[i] -= 1
            size -= 1
            new = c0
        else:
            new = c1
        check(new <= old, 'cost_monotonicity')
    h = (g+1)//2
    check(sum(v>=2 for v in hits)>=h and size*H<24*B*g, 'partial_certificates')
    check(4*B*h>H and size*H<=48*B*h, 'certificate_bounds')
    if size*H<24*B*g and size<s: counts['strict_compression'] += 1

for H in range(6,11):
    for R in (1,2,3,5,8):
        for trial in range(4):
            g = rng.randrange(3*H,5*H+1)
            rr = [rng.randint(1,R) for _ in range(g)]
            m = sum(rr)
            s = m-1
            if s < H*max(rr): continue
            groups = [(r,set(rng.sample(range(s),H*r))) for r in rr]
            certificate(groups,H,R)
            counts['synthetic_families'] += 1

def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

# Exact pair capacities and independent-phase probabilities for small supports.
for P in range(3,18):
    primes = [p for p in range(P+1,2*P+1) if prime(p)]
    W = min(P*P,24)
    supports = [set(t) for k in range(4) for t in it.combinations(range(W),k)]
    supports += [set(rng.sample(range(W),rng.randint(4,min(10,W)))) for _ in range(20)]
    for T in supports:
        cs = [sum(v>=2 for v in Counter(x%p for x in T).values()) for p in primes]
        check(sum(cs)<=math.comb(len(T),2), 'pair_capacity')
        probs = [F(c,p) for c,p in zip(cs,primes)]
        dist = [F(1)]
        for q in probs:
            new = [F(0)]*(len(dist)+1)
            for i,v in enumerate(dist): new[i] += (1-q)*v; new[i+1] += q*v
            dist = new
        check(sum(dist)==1, 'probability_normalization')
        for h in range(1,len(primes)+1):
            exact = sum(dist[h:])
            symmetric = sum(math.prod(t) for t in it.combinations(probs,h))
            bound = F(math.comb(len(T),2)**h,P**h*math.factorial(h))
            check(exact<=symmetric<=bound, 'exact_probability_bounds')

# Greedy F_R=R^2 alternative, with arbitrary compatible cofactor phases.
for P,R,H in [(59,2,6),(127,3,6),(257,4,7),(503,5,8)]:
    W0=2*P*R*R
    W=W0*H
    assert W<=P*P
    primes=[p for p in range(P+1,2*P+1) if prime(p)]
    for trial in range(10):
        p=rng.choice(primes)
        c=rng.randrange(p)
        start=rng.randrange(-10**25,10**25)
        residues=[None]+[c+p*rng.randrange(a) for a in range(1,R+1)]
        unions=[set() for _ in range(R+1)]
        for b in range(H):
            lo=start+b*W0; hi=lo+W0
            rows=[]
            for a in range(1,R+1):
                d=a*p
                first=lo+(residues[a]-lo)%d
                sites=set(range(first,hi,d))
                check(len(sites)>=R and all(x%p==c and x%d==residues[a] for x in sites), 'arithmetic_row_checks')
                rows.append(sites); unions[a].update(sites)
            used=set()
            for sites in rows:
                chosen=min(sites-used); used.add(chosen)
            check(len(used)==R, 'greedy_block_matchings')
        for mask in range(1,1<<R):
            inds=[a for a in range(1,R+1) if mask>>(a-1)&1]
            check(len(set().union(*(unions[a] for a in inds)))>=H*len(inds), 'arithmetic_subset_quotas')
        counts['arithmetic_families']+=1
counts['failures']=0
print(json.dumps(dict(sorted(counts.items())),indent=2))
