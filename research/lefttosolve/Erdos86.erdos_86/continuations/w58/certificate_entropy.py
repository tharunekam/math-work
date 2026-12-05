"""Exact integer checks of certificate charging in every square-free three-cube."""
from itertools import combinations, product
from random import Random

N = 8
AXES = range(3)


def conditions(axis):
    other = [j for j in AXES if j!=axis]
    terms = []
    for pattern in product((-1,0,1), repeat=2):
        scope = sum(1<<j for j,v in zip(other,pattern) if v>=0)
        bits = sum(1<<j for j,v in zip(other,pattern) if v==1)
        sites = sum(1<<x for x in range(N) if x & scope==bits)
        terms.append((scope,bits,sites))
    return sorted(terms,key=lambda t:(t[0].bit_count(),t[0],t[1]))


def row(i,word):
    return sum(1<<x for x in range(N)
               if (word >> ((x & ((1<<i)-1))+((x>>(i+1))<<i)))&1)


ROWS = [[row(i,p) for p in range(16)] for i in AXES]
TERMS = [[[(s,b,t) for s,b,t in conditions(i) if not t & ~r]
          for r in ROWS[i]] for i in AXES]


def check(graph,model):
    widths = {}
    counts = {}
    total, charges, costs, missed = 0,0,0,0
    for x in range(N):
        assigned = {}
        for i in AXES:
            gi = ROWS[i][model[i]]
            if (ROWS[i][graph[i]] & gi)>>x & 1:
                t = next(z for z in TERMS[i][model[i]] if (z[2]>>x)&1)
                assigned[i] = t[0]
                key = i,t
                counts[key] = counts.get(key,0)+1
                widths[key] = t[0].bit_count()
        d = len(assigned)
        total += d
        demand = d*(d-1)//2
        charge = sum(s.bit_count() for s in assigned.values())
        errors = sum((ROWS[i][model[i]] & ~ROWS[i][graph[i]]) >> (x^(1<<j)) & 1
                     for i in AXES for j in AXES if i!=j)
        assert demand <= charge+errors
        costs += charge
        charges += demand
        missed += errors
    assert all(c * (1<<widths[k]) <= N for k,c in counts.items())
    assert total*(total-N) <= 2*N*charges <= 2*N*(costs+missed)
    assert missed == 2*sum((ROWS[i][model[i]] & ~ROWS[i][graph[i]]).bit_count() for i in AXES)
    t = sum(len(TERMS[i][model[i]]) for i in AXES)
    if total:
        assert (1<<costs)*total**total <= (N*t)**total


def main():
    rng=Random(86)
    valid=0
    for g in product(range(16),repeat=3):
        if any(all(ROWS[i][g[i]]>>(x^k)&1 for i,k in
                   ((i,0),(j,0),(i,1<<j),(j,1<<i)))
               for i,j in combinations(AXES,2) for x in range(N)
               if not x & ((1<<i)|(1<<j))):
            continue
        valid+=1
        check(g,g)
        check(g,[rng.randrange(16) for _ in AXES])
    assert valid==2902
    print("square-free Q3 graphs checked",valid)
    print("exact and approximate cover comparisons",2*valid)


if __name__=="__main__":
    main()
