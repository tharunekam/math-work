"""Exact coefficients in ascending gaps. Test the global inequality, not individual swaps."""
from collections import Counter
from functools import cache
from itertools import permutations
from math import prod
import sys

@cache
def by_diagonal(n):
    counts = Counter()
    for p in permutations(range(n)):
        v = [0] * (n - 1)
        for i, j in enumerate(p):
            if i==j:
                break
            v[abs(i-j) - 1] += 1
        else:
            counts[tuple(v)] += 1
    return counts

@cache
def expand(v):
    width = len(v)
    if not any(v):
        return {(0,)*width:1}
    k = max(i for i, e in enumerate(v) if e)
    prev = list(v)
    prev[k] -= 1
    out = Counter()
    for e, c in expand(tuple(prev)).items():
        for i in range(k+1):
            new = e[:i]+(e[i]+1,)+e[i+1:]
            out[new] += c
    return out

def gap_poly(n, order):
    out=Counter()
    counts=by_diagonal(n)
    for v,c in counts.items():
        ranks=[0]*(n-1)
        for i,a in enumerate(order): ranks[a]=v[i]
        for e,b in expand(tuple(ranks)).items():out[e]+=b*c
    return out

def main(n):
    base=tuple(range(n-1))
    compare=gap_poly(n,base)
    for test,x in enumerate(permutations(base),start=1):
        other=gap_poly(n,x)
        for e in compare:
            if other[e]<compare[e]:
                print('negative global gap coefficient',n,x,e,other[e],compare[e], 'permutations scanned',test,flush=True)
                return
    print('all global coefficients nonnegative',n,test,flush=True)
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):main(n)
