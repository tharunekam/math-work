from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import random

rng = random.Random(481211)
counts = Counter()

def check_family(family, theta, read_bound=None):
    r = max(Counter(x for S in family for x in S).values(), default=1)
    if read_bound is not None:
        assert r <= read_bound
        r = read_bound
    # E[2^S] = E[prod(1+I_q)] = sum_J theta^|union(J)|.
    moment = F(0)
    for mask in range(1 << len(family)):
        U = set().union(*(family[i] for i in range(len(family)) if mask >> i & 1))
        moment += theta ** len(U)
        counts['exact_subset_moment_terms'] += 1
    rhs = F(1)
    for U in family:
        rhs *= 1 + (2**r - 1) * theta**len(U)
    assert moment**r <= rhs
    counts['read_r_moments'] += 1
    # Separate exhaustive check for small bit universes.
    bits = sorted(set().union(*family))
    if len(bits) <= 12:
        exact_m = exact_mean = F(0)
        for mask in range(1 << len(bits)):
            kept = {a for i,a in enumerate(bits) if mask >> i & 1}
            s = sum(U <= kept for U in family)
            prob = theta**len(kept) * (1-theta)**(len(bits)-len(kept))
            exact_m += prob * 2**s
            exact_mean += prob * s
            counts['exact_thinnings'] += 1
        assert exact_m == moment
        assert exact_mean == sum(theta**len(U) for U in family)
        counts['exact_survival_means'] += 1

for _ in range(180):
    n = rng.randrange(2, 11)
    family = [set(rng.sample(range(n),rng.randrange(1,n+1))) for _ in range(rng.randrange(1,8))]
    check_family(family,rng.choice([F(1,2),F(1,3),F(2,3),F(3,5)]))

def planted(t,R,k,latin):
    # Independent integer coordinates; base 16 makes every triple identity exact.
    nxt = 0
    def fresh():
        nonlocal nxt
        v = 16**nxt
        nxt += 1
        return v
    P = [fresh() for _ in range(t)]
    Q = [fresh() for _ in range(R)]
    Z = [fresh() for _ in range(k)]
    sites = P+Q
    cells = {}
    for j,z in enumerate(Z):
        U = [fresh() for _ in range(max(t,R) if latin else t*R)]
        sites += U
        for i,p in enumerate(P):
            for l,q in enumerate(Q):
                u = U[(i+l)%max(t,R) if latin else i*R+l]
                v = fresh()
                w = z+q-p-u-v
                cells[j,p,q] = (u,v,w)
                sites += [v,w]
    assert len(set(sites)) == len(sites)
    triples = {}
    for w in combinations_with_replacement(sorted(sites),3):
        assert sum(w) not in triples
        triples[sum(w)] = w
        counts['genuine_triple_sums'] += 1
    # Compute eligibility from the actual row, not from the planted records.
    fam = []
    for q in sites:
        if q in P: continue
        words = [triples.get(z+q-p) for z in Z for p in P]
        if any(w is None for w in words): continue
        anchors = [a for w in words for a in w]
        if len(set(anchors)) != 3*t*k or set(anchors)&(set(P)|{q}): continue
        fam.append(set(anchors))
        counts['eligible_centres'] += 1
        for j,z in enumerate(Z):
            for i,p in enumerate(P):
                w = words[j*t+i]
                if q in Q: assert set(w)==set(cells[j,p,q])
                counts['actual_word_checks'] += 1
    assert len(fam) >= R
    # The planted cases are kept small enough for exact inclusion-exclusion.
    assert len(fam) <= 12
    for theta in [F(1,2),F(2,3),F(1,5)]:
        check_family(fam,theta,t*k)
        check_family(fam,theta,t) # fixed disjoint cohorts in the planted family
    counts['planted_rows'] += 1

for t,R,k in [(1,3,1),(2,2,1),(2,3,1),(2,4,1),(3,3,1),(2,2,2),(2,3,2),(3,2,2)]:
    for latin in [False,True]: planted(t,R,k,latin)

# Exact combinatorial arity truncation, independent of probability.
for L,t,k in product(range(1,41),range(1,41),range(1,41)):
    if t*k < L: continue
    a=min(t,L); b=(L+a-1)//a
    assert a<=t and b<=k and L<=a*b<=2*L
    counts['arity_truncations'] += 1
print(dict(counts))
