#!/usr/bin/env python3
"""Exact finite regression for mixed-scale moment and peeling certificates."""
from itertools import product, combinations_with_replacement, permutations
from fractions import Fraction
from random import Random
from collections import defaultdict
from math import prod

rng = Random(4120261207)

def rank(columns, p=None):
    if not columns:
        return 0
    rows = [list(row) for row in zip(*columns)]
    if p is None:
        rows = [[Fraction(v) for v in row] for row in rows]
    else:
        rows = [[v % p for v in row] for row in rows]
    r = 0
    for j in range(len(columns)):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inv = 1 / rows[r][j] if p is None else pow(rows[r][j], -1, p)
        rows[r] = [v * inv for v in rows[r]]
        if p:
            rows[r] = [v % p for v in rows[r]]
        for i in range(r+1, len(rows)):
            c = rows[i][j]
            rows[i] = [u-c*v for u,v in zip(rows[i],rows[r])]
            if p:
                rows[i] = [v % p for v in rows[i]]
        r += 1
        if r == len(rows):
            break
    return r

def greedy_b3(n, start=0):
    A = [start]
    while len(A) < n:
        x = A[-1]+1
        while True:
            B=A+[x]
            vals=[sum(c) for c in combinations_with_replacement(B,3)]
            if len(set(vals)) == len(vals):
                A=B
                break
            x += 1
    return A

def choose_certificate(cols,p):
    order=list(range(len(cols)));rng.shuffle(order)
    P=[]
    for i in order[:rng.randrange(len(cols)+1)]:
        if rank([cols[j] for j in P+[i]],p)==len(P)+1:
            P.append(i)
    blocks=[[] for _ in range(6)]
    for i in order:
        if i in P or rng.random()<0.15:
            continue
        order_blocks=list(range(6));rng.shuffle(order_blocks)
        for b in order_blocks:
            if rank([cols[j] for j in P+blocks[b]+[i]],p)==len(P)+len(blocks[b])+1:
                blocks[b].append(i);break
    return P,blocks

def bound6(cols,sets,weights,P,blocks,p):
    I=set(sum(blocks,[]));P=set(P)
    assert not (I & P)
    R=1
    for i,(A,w) in enumerate(zip(sets,weights)):
        if i in P:
            if p:
                residues=defaultdict(int)
                for a,wi in zip(A,w):residues[a%p]+=wi
                U=max(residues.values())
            else:U=max(w)
            R*=U**6
        elif i in I:
            W=1+3*(max(A)-min(A))//p if p else 1
            R*=6*W*sum(wi**2 for wi in w)**3
        else:R*=sum(w)**6
    return R

def all_counts(cols,sets,weights,p):
    counts=defaultdict(int)
    for record in product(*[list(zip(A,w)) for A,w in zip(sets,weights)]):
        target=tuple(sum(a*c[j] for (a,_),c in zip(record,cols)) for j in range(len(cols[0])))
        if p:target=tuple(t%p for t in target)
        counts[target]+=prod(w for _,w in record)
    return counts

def moment_counts(A,w,p):
    out=defaultdict(int)
    for x,y,z in product(zip(A,w),repeat=3):
        key=x[0]+y[0]+z[0]
        if p:key%=p
        out[key]+=x[1]*y[1]*z[1]
    return sum(v*v for v in out.values())

A0=greedy_b3(7)
rows=[]
for _ in range(32):
    d=rng.randrange(1,5);c=rng.randrange(-50,51)
    A=[d*a+c for a in A0]
    vals=[sum(t) for t in combinations_with_replacement(A,3)]
    assert len(set(vals))==len(vals)
    rows.append(A)
checks=0;entries=0;systems=0;moment_tests=0
for _ in range(180):
    A=rng.choice(rows)
    k=rng.randrange(1,7);r=rng.randrange(1,4)
    cols=[tuple(rng.randrange(-4,5) for _ in range(r)) for _ in range(k)]
    sets=[rng.sample(A,rng.randrange(1,5)) for _ in range(k)]
    weights=[[rng.randrange(0,6) for a in B] for B in sets]
    for p in (None,2,3,7,17):
        for B,w in zip(sets,weights):
            W=1+3*(max(B)-min(B))//p if p else 1
            assert moment_counts(B,w,p)<=6*W*sum(wi*wi for wi in w)**3
            moment_tests+=1
        counts=all_counts(cols,sets,weights,p)
        systems+=1
        for _ in range(4):
            P,blocks=choose_certificate(cols,p)
            R=bound6(cols,sets,weights,P,blocks,p)
            assert max(counts.values())**6<=R
            entries+=len(counts);checks+=1
# Check unit coefficient signed uniqueness with injective tuples, including
# mixed signs and cases whose target is itself a site.
peels=0
for A in rows:
    for k in (1,2,3):
        for signs in product((-1,1),repeat=k):
            fibres=defaultdict(list)
            for tup in permutations(A,k):
                t=sum(a*s for a,s in zip(tup,signs))
                fibres[t].append(tup)
            for t,reps in fibres.items():
                positive=tuple(sorted(a for a,s in zip(reps[0],signs) if s==1))
                negative=tuple(sorted(a for a,s in zip(reps[0],signs) if s==-1))
                assert len(reps)<=6
                for rec in reps:
                    assert tuple(sorted(a for a,s in zip(rec,signs) if s==1))==positive
                    assert tuple(sorted(a for a,s in zip(rec,signs) if s==-1))==negative
                peels+=1
print(f'{len(rows)} genuine B3 rows; {moment_tests} weighted moment checks; {systems} systems; {checks} independent-block/pivot certificates; {entries} target entries covered; {peels} proper signed peeling fibres; all passed')

# Plant a true six-base instance and a pivot followed by six quotient bases.
# Use nontrivial wrap and different slot supports, and count exact targets.
for cols,P,blocks in [
    ([(1,)]*6,[],[[i] for i in range(6)]),
    ([(1,0)]+[(j,1) for j in range(6)], [0],[[i] for i in range(1,7)]),
    ([(1,0),(0,1)]*6,[],[[2*i,2*i+1] for i in range(6)])
]:
    A=rows[0]; sets=[rng.sample(A,2) for _ in cols];weights=[[1,2] for _ in cols]
    for p in (None,2,5,19):
        counts=all_counts(cols,sets,weights,p)
        assert max(counts.values())**6<=bound6(cols,sets,weights,P,blocks,p)
print('12 planted full six-base and quotient-base certificates passed')

# Verify dense finite moment-curve rows and explicitly find proper short
# six-site defects. These are positive examples, not root counterexamples.
from itertools import combinations
from collections import Counter
for p in (17,29,43,61,79):
    b=3*p
    A=[x+b*(x*x%p)+b*b*(x*x*x%p) for x in range(p)]
    vals=[sum(t) for t in combinations_with_replacement(A,3)]
    assert len(set(vals))==len(vals)
    S={sum(t):t for t in combinations(A,3)}
    assert len(S)==p*(p-1)*(p-2)//6
    H=1200
    cells=defaultdict(list)
    for s,t in S.items():cells[s//H].append((s,t))
    all_d=Counter();proper=Counter()
    for cell in cells.values():
        for (s,a),(t,b_) in combinations(cell,2):
            d=abs(s-t);all_d[d]+=1
            if set(a).isdisjoint(b_):proper[d]+=1
    assert sum(all_d.values())>=len(S)//2
    assert proper
    d,count=proper.most_common(1)[0]
    # Count all global primitive pairs at the planted displacement.
    inc=Counter();pairs=[]
    for s,t in S.items():
        if s+d in S and set(t).isdisjoint(S[s+d]):
            hi=S[s+d];lo=t;pairs.append((hi,lo));inc.update(hi)
    assert len(pairs)>=count and max(inc.values())<=p*(p-1)//2
    a=max(inc,key=inc.get);star=[(u,v) for u,v in pairs if a in u]
    # Exact opposite-sign and same-sign fixed-secondary-site cap.
    secondary=Counter(x for u,v in star for x in (*u,*v) if x!=a)
    assert max(secondary.values())<=2*p
    print(f'p={p}: {len(S)} distinct-site triples; planted d={d}; {len(pairs)} primitive pairs; star size {len(star)}')
