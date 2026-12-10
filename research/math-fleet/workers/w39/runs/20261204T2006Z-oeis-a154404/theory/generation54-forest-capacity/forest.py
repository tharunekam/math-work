"""W39 g54: exact forest-capacity example and finite sharpness regression."""
from itertools import product, permutations
from math import isqrt, prod
from collections import defaultdict
import json
# p, exact pair period, support, forbidden unit tuple. Core u=1 mod 12, m=6.
rows=[(11,10,(5,),(4,)),
      (13,28,(7,),(1,)),(29,14,(7,),(2,)),(211,42,(7,),(3,)),(421,84,(7,),(4,)),
      (71,70,(5,7),(1,5)),(911,70,(5,7),(1,6)),(141961,140,(5,7),(3,5)),
      (79,78,(13,),(1,)),(233,52,(13,),(2,)),(521,26,(13,),(3,)),(859,78,(13,),(4,)),(135721,156,(13,),(5,)),
      (131,130,(5,13),(2,6)),(1951,390,(5,13),(2,7)),(2081,130,(5,13),(2,8)),(2731,390,(5,13),(2,9)),(24571,130,(5,13),(2,10)),(866581,390,(5,13),(2,11)),(37928281,390,(5,13),(2,12))]
coords=(5,7,13); L=12*prod(coords)
def crt(res,mods):
    M=prod(mods)
    return sum(r*(M//m)*pow(M//m,-1,m) for r,m in zip(res,mods))%M
def fib(n,p):
    if not n:return 0,1
    a,b=fib(n//2,p);c=a*(2*b-a)%p;d=(a*a+b*b)%p
    return (d,(c+d)%p) if n%2 else (c,d)
# Primary full-period recurrence, exact trial primality and all core-unit assignments.
assert len({r[0] for r in rows})==len(rows)
tables=[]; residues=[]
for p,P,S,t in rows:
    assert all(p%d for d in range(2,isqrt(p)+1))
    a,b=0,1;seq=[]
    while True:
        seq.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    assert len(seq)==P and 6*L%P==0
    assert tuple(q for q in coords if P%q==0)==S
    u=crt([1]+[dict(zip(S,t)).get(q,1) for q in coords],[12]+list(coords))
    z=seq[6*u%P]; assert z
    tables.append(seq);residues.append(z)
primary={}; fibers=[defaultdict(set) for _ in rows]
for u in range(1,L,12):
    if any(u%q==0 for q in coords):continue
    x=tuple(u%q for q in coords); d=dict(zip(coords,x)); hits=[]
    for i,(p,P,S,t) in enumerate(rows):
        val=tables[i][6*u%P]; cell=tuple(d[q] for q in S);fibers[i][cell].add(val)
        assert (val==residues[i])==(cell==t)
        if val==residues[i]:hits.append(i)
    primary[x]=tuple(hits)
# Check *every* possible residue has at most one hit tuple, not just selected R.
for f,(p,P,S,t) in zip(fibers,rows):
    assert len(f)==prod(q-1 for q in S) and all(len(v)==1 for v in f.values())
    assert len(set(next(iter(v)) for v in f.values()))==len(f)
# Independent doubling / Eratosthenes / Cartesian reconstruction, both parity multipliers.
N=isqrt(max(r[0] for r in rows));sieve=bytearray(b'\1')*(N+1);sieve[:2]=b'\0\0'
for d in range(2,isqrt(N)+1):
    if sieve[d]:sieve[d*d:N+1:d]=b'\0'*((N-d*d)//d+1)
for p,P,S,t in rows:
    assert all(p%d for d in range(2,isqrt(p)+1) if sieve[d])
    assert fib(P,p)==(0,1) and all(fib(d,p)!=(0,1) for d in range(1,P) if P%d==0)
secondary={}; audit_fibers={m:[defaultdict(set) for _ in rows] for m in (2,6)}
for x in product(*(range(1,q) for q in coords)):
    u=crt([1]+list(x),[12]+list(coords)); d=dict(zip(coords,x));hits=[]
    for i,(p,P,S,t) in enumerate(rows):
        cell=tuple(d[q] for q in S)
        for m in (2,6):audit_fibers[m][i][cell].add(fib(m*u,p)[0])
        if fib(6*u,p)[0]==residues[i]:hits.append(i)
    secondary[x]=tuple(hits)
assert primary==secondary and len(primary)==288
for m,fs in audit_fibers.items():
    for f,(p,P,S,t) in zip(fs,rows):
        assert len(f)==prod(q-1 for q in S) and all(len(v)==1 for v in f.values())
        assert len(set(next(iter(v)) for v in f.values()))==len(f)
success=[x for x,h in primary.items() if not h];exclusive=[sum(h==(i,) for h in primary.values()) for i in range(len(rows))]
assert len(success)==7 and {x[0] for x in success}=={3} and min(exclusive)>0
# For every variable order some legal prefix has no legal immediate continuation.
dead={}
for order in permutations(coords):
    states=[{}];dead_count=0
    for q in order:
        following=[]
        for state in states:
            children=[]
            for v in range(1,q):
                z=state|{q:v}
                if not any(set(S)<=set(z) and tuple(z[j] for j in S)==t for p,P,S,t in rows):children.append(z)
            if not children:dead_count+=1
            following.extend(children)
        states=following
    assert dead_count>0 and len(states)==7;dead[','.join(map(str,order))]=dead_count
# The capacity certificate works for *all* assignments of target residues, either parity.
# With v=5 as root, k7=6-4=2, k13=12-5=7, k5=4-1-floor(3/2)-floor(7/7)=1.
k7,k13=6-4,12-5;k5=4-1-3//k7-7//k13;assert k5==1
M=2*prod(r[0] for r in rows);R=crt([1]+residues,[2]+[r[0] for r in rows]);u=min(crt([1]+list(x),[12]+list(coords)) for x in success)
assert all((R-fib(6*u,p)[0])%p for p,*_ in rows) and R%2==1
# Exhaustively regress the abstract sharp recursion on binary 3-variable trees:
# one two-edge star, and one size-three hyperedge. For exact budgets record actual
# minimum then take coordinatewise prefix minima to implement 'at most' budgets.
def regression(edges):
    supports=[(i,) for i in range(3)]+edges
    tuples=[list(product(range(2),repeat=len(s))) for s in supports]
    masks=[range(1<<len(t)) for t in tuples];counts={};cases=0
    assignments=list(product(range(2),repeat=3))
    for ms in product(*masks):
        budget=tuple(m.bit_count() for m in ms)
        allowed=set()
        for a in assignments:
            if all(not (m>>ts.index(tuple(a[i] for i in s))&1) for m,ts,s in zip(ms,tuples,supports)):allowed.add(a[0])
        k=len(allowed);counts[budget]=min(k,counts.get(budget,2));cases+=1
    checks=0
    for budget in sorted(counts,key=sum):
        for i,v in enumerate(budget):
            if v:counts[budget]=min(counts[budget],counts[budget[:i]+(v-1,)+budget[i+1:]])
        child=[2-budget[1],2-budget[2]]
        if not all(child):pred=0
        elif len(edges)==1:pred=max(0,2-budget[0]-budget[3]//prod(child))
        else:pred=max(0,2-budget[0]-sum(b//k for b,k in zip(budget[3:],child)))
        assert counts[budget]==pred,(budget,counts[budget],pred);checks+=1
    return dict(placements=cases,budget_vectors=checks)
star=regression([(0,1),(0,2)]);hyper=regression([(0,1,2)])
print(json.dumps(dict(primes=len(rows),assignments=len(primary),selected_predicate_checks=len(rows)*len(primary),audit_both_parity_predicate_checks=2*len(rows)*len(primary),universal_min_root_values=k5,child_feasible_bounds=[k7,k13],successes=len(success),exclusive_counts=exclusive,dead_prefixes=dead,example_residues=residues,u=u,M=str(M),R=str(R),star_regression=star,hyperedge_regression=hyper),sort_keys=True))
# Sharp charged-star example: four hub unary atoms, six 5--7 atoms, seven 5--13 atoms.
# The leaf unary sets remain those of the zero-charge example. All four hub values
# have one unary hit. The edge to 7 blocks both otherwise safe leaf values at hubs
# 1,2,3; the edge to 13 blocks all seven safe leaf values at hub 4.
charged=[(5,20,(5,),(1,)),(11,10,(5,),(2,)),(31,30,(5,),(3,)),(61,60,(5,),(4,))]
charged += [r for r in rows if r[2] in ((7,),(13,))]
charged += [(p,P,(5,7),cell) for (p,P),cell in zip(
    [(71,70),(911,70),(141961,140),(21211,210),(767131,210),(8288823481,420)],
    product(range(1,4),(5,6)))]
charged += [(p,P,S,(4,t[1])) for p,P,S,t in rows if S==(5,13)]
assert len(charged)==26 and len({r[0] for r in charged})==26
charged_cert={}; charged_tables=[]
for p,P,S,t in charged:
    assert all(p%d for d in range(2,isqrt(p)+1))
    a,b=0,1;seq=[]
    while True:
        seq.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    assert len(seq)==P and fib(P,p)==(0,1) and all(fib(d,p)!=(0,1) for d in range(1,P) if P%d==0)
    assert tuple(q for q in coords if P%q==0)==S
    charged_tables.append(seq)
for m in (2,6):
    Rparity=int(m==6); zs=[]; grid={}; fmaps=[defaultdict(set) for r in charged]
    for (p,P,S,t),seq in zip(charged,charged_tables):
        u=crt([1]+[dict(zip(S,t)).get(q,1) for q in coords],[12]+list(coords))
        z=seq[m*u%P];assert z==fib(m*u,p)[0] and z;zs.append(z)
    for x in product(*(range(1,q) for q in coords)):
        u=crt([1]+list(x),[12]+list(coords));d=dict(zip(coords,x));hits=0
        for i,((p,P,S,t),seq) in enumerate(zip(charged,charged_tables)):
            cell=tuple(d[q] for q in S);z=fib(m*u,p)[0];assert z==seq[m*u%P]
            assert (z==zs[i])==(cell==t)
            fmaps[i][cell].add(z);hits+=z==zs[i]
        grid[x]=hits
    for f,(p,P,S,t) in zip(fmaps,charged):
        assert len(f)==prod(q-1 for q in S) and all(len(v)==1 for v in f.values())
        assert len(set(next(iter(v)) for v in f.values()))==len(f)
        assert all(0 not in v for v in f.values())
    assert min(grid.values())==2 and all(min(k for x,k in grid.items() if x[0]==v)==2 for v in range(1,5))
    M=2*prod(r[0] for r in charged);R=crt([Rparity]+zs,[2]+[r[0] for r in charged])
    assert R%2==Rparity and all(R%r[0]==z for r,z in zip(charged,zs))
    hist={k:sum(v==k for v in grid.values()) for k in set(grid.values())}
    charged_cert[str(m)]=dict(R=str(R),M=str(M),residues=zs,minimum=min(grid.values()),histogram=hist,checks=len(grid)*len(charged))
# Aggregate min-sum bound: C_5 <= 4+floor(6/2)+floor(7/7)=8; min <=2.
# For fixed local caps whose total is <=2 the stronger min-sum bound need not
# be recovered: enumerate all five cap allocations and test the robust recursion.
fixed_caps=[]
for a,b,c,d,e in product(range(3),repeat=5):
    if a+b+c+d+e>2:continue
    k7=6-4//(b+1);k13=12-5//(c+1)
    root=max(0,4-4//(a+1)-6//((d+1)*k7)-7//((e+1)*k13))
    fixed_caps.append(root)
# The fixed-cap recursion may certify <=2 with particular caps; report honestly.
print(json.dumps(dict(charged_primes=len(charged),universal_cost_sum_upper=8,universal_min_hit_upper=2,per_parity=charged_cert,fixed_cap_allocations=len(fixed_caps),best_fixed_cap_root=max(fixed_caps)),sort_keys=True))
