"""Exact finite checks for NativeHigherTuran.md. Run with Python 3."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial
import json
import random


def sums(row, order):
    return [sum(t) for t in combinations_with_replacement(row, order)]


def bh(row, order):
    vals = sums(row, order)
    return len(vals) == len(set(vals))


def primitive_spectrum(row, order):
    """Coefficients for 2k distinct ordered labels with balanced signs."""
    idx = set(range(len(row)))
    out = Counter()
    for left in combinations(sorted(idx), order):
        pos = sum(row[i] for i in left)
        for right in combinations(sorted(idx.difference(left)), order):
            out[pos - sum(row[i] for i in right)] += factorial(order)**2
    return out


def gaussian_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def gaussian_mul(x, y):
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def phase_value(phases, k):
    poly = {(0, 0): (1, 0)}
    for z in phases:
        new = dict(poly)
        for (a,b), val in poly.items():
            for i,j,w in [(a+1,b,z),(a,b+1,(z[0],-z[1]))]:
                if i<=k and j<=k:
                    new[i,j] = gaussian_add(new.get((i,j), (0,0)), gaussian_mul(w,val))
        poly = new
    re, im = poly.get((k,k), (0,0))
    assert im == 0
    return re * factorial(k)**2


def extend(rows,s,d):
    used = set(sums(rows,s))
    if any(x-d in used for x in used):
        return rows, False
    power = 16*s*(max([1]+rows)+d+1)
    tag = power**(2*s)
    new = [tag+power**i for i in range(1,2*s)]
    last = tag+sum((1 if i<=s else -1)*power**i for i in range(1,2*s))-d
    new.append(last)
    assert sum(new[:s])-sum(new[s:]) == d
    merged = sorted(rows+new)
    assert len(merged) == len(set(merged))
    assert bh(merged,2*s)
    return merged, True


def check():
    rng = random.Random(41707)
    out = dict(spectrum_cases=0, native_coefficients=0, proper_fourier_labels=0,
               gaussian_phase_cases=0, endpoint_insertions=0, endpoint_sums=0)
    for h,s in [(3,1),(4,1),(5,1),(5,2),(6,1),(6,2),(7,2),(7,3)]:
        k=h-s
        n=2*k+1
        ambient=[(2*h+1)**j for j in range(n+2)]
        for omitted in [(0,n+1),(1,n),(2,5)]:
            row=[x for i,x in enumerate(ambient) if i not in omitted]
            cloud=set(sums(ambient,s))
            native={x-y for x in cloud for y in cloud}
            spec=primitive_spectrum(row,k)
            assert not (set(spec) & native)
            assert sum(spec.values()) == factorial(n)//factorial(n-2*k)
            assert all(spec[t]==spec[-t] for t in spec)
            out["spectrum_cases"]+=1
            out["native_coefficients"]+=len(native)
            out["proper_fourier_labels"]+=len(spec)
    roots=[(1,0),(-1,0),(0,1),(0,-1)]
    for k in range(2,7):
        for n in [2*k-1,2*k,2*k+3,3*k]:
            for phases in [[roots[0]]*n,[roots[j%4] for j in range(n)]]+[
                [rng.choice(roots) for _ in range(n)] for _ in range(48)]:
                t2=sum(x for x,y in phases)**2+sum(y for x,y in phases)**2
                val=phase_value(phases,k)
                assert abs(val-t2**k) <= factorial(2*k)*n*max(n,t2)**(k-1)
                if phases.count(phases[0]) == n:
                    assert val == (factorial(n)//factorial(n-2*k) if n>=2*k else 0)
                out["gaussian_phase_cases"]+=1
    for s in [1,2,3]:
        row=[0]
        for d in range(1,5 if s<3 else 4):
            row,added=extend(row,s,d)
            cloud=set(sums(row,s))
            assert all(any(x-j in cloud for x in cloud) for j in range(1,d+1))
            out["endpoint_insertions"]+=int(added)
            out["endpoint_sums"]+=len(sums(row,2*s))
    return out


if __name__ == "__main__":
    print(json.dumps(check(),sort_keys=True,indent=2))
