"""Recompute all eight-pin angular sections using integer nullspaces on coordinate faces."""
from itertools import combinations, product
from math import gcd
from functools import reduce
from pathlib import Path
import json

lock = json.loads(Path(__file__).with_name("eight-angular-charts.json").read_text())

def primitive(row):
    g = reduce(gcd, row, 0)
    return tuple(x // g for x in row) if g else tuple(row)

def extreme_rays(matrix, r):
    # Enumerate all coordinate faces. An extreme positive support has nullity one.
    rays = []
    for count in range(1, r+1):
        for cols in combinations(range(r), count):
            mask = sum(1 << x for x in cols)
            if any(old & mask == old for old, _ in rays):
                continue
            basis = {}
            for constraint in matrix:
                row = tuple(constraint[j] for j in cols)
                for col, b in sorted(basis.items()):
                    if row[col]:
                        row = primitive([b[col]*x-row[col]*y for x,y in zip(row,b)])
                pivot = next((j for j,x in enumerate(row) if x), None)
                if pivot is not None:
                    basis[pivot] = row
            if len(basis) != count-1:
                continue
            free = next(i for i in range(count) if i not in basis)
            v = [0]*count
            v[free] = 1
            for i,b in sorted(basis.items(), reverse=True):
                value = -sum(b[j]*v[j] for j in range(i+1,count))
                v = [x*b[i] for x in v]
                v[i] = value
                v = list(primitive(v))
            if max(v) < 0:
                v = [-x for x in v]
            if min(v) <= 0:
                continue
            big = [0]*r
            for j,x in zip(cols,v):
                big[j] = x
            rays.append((mask,tuple(big)))
    return tuple(v for _,v in sorted(rays))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def examine(word,r,counters):
    def count(fragment):
        return tuple(sum(x >= j for x in fragment) for j in range(r))
    turn = count(word)
    arcs = [count(word[i:j]) for i,j in combinations(range(8),2)]
    memo = set()
    def search(matrix,rays):
        if rays in memo:
            return
        memo.add(rays)
        counters[0] += 1
        total = tuple(dot(turn,v) for v in rays)
        existing = set()
        forms = []
        for a in arcs:
            x = tuple(dot(a,v) for v in rays)
            y = tuple(t-b for t,b in zip(total,x))
            canonical = min(x,y)
            if canonical not in existing:
                existing.add(canonical)
                forms.append((a,x))
        n = len(forms)
        if n <= 8:
            if len(rays)>2:
                raise ValueError("unclassified higher-dimensional terminal")
            if len(rays)==1 and dot(turn,rays[0])>20:
                raise ValueError("unclassified isolated host")
            counters[len(rays)] += 1
            return
        links = [{} for _ in forms]
        degrees = [0]*n
        for i, (a, x) in enumerate(forms):
            for j,(b,y) in enumerate(forms[:i]):
                choices = []
                for normal, vals in [
                    (tuple(v-w for v,w in zip(a,b)),[v-w for v,w in zip(x,y)]),
                    (tuple(v+w-t for v,w,t in zip(a,b,turn)),[v+w-t for v,w,t in zip(x,y,total)]),
                ]:
                    if min(vals)<0<max(vals):
                        choices.append(normal)
                if choices:
                    links[i][j]=links[j][i]=choices
                    degrees[i]+=len(choices)
                    degrees[j]+=len(choices)
        order = sorted(range(n),key=degrees.__getitem__)
        bestscore = 10**5
        best = []
        for seed in order[:5]:
            chosen = [seed]
            score = 0
            while len(chosen)<9:
                candidates = (i for i in order if i not in chosen)
                def weight(i):
                    return sum(len(links[i].get(j,())) for j in chosen)
                i = min(candidates,key=weight)
                score += weight(i)
                chosen.append(i)
            if score<bestscore:
                bestscore,best=score,chosen
                if score==0:
                    break
        for i,j in combinations(best,2):
            for normal in links[i].get(j,()):
                child = (*matrix,normal)
                search(child,extreme_rays(child,r))
    search((),tuple(tuple(int(i==j) for j in range(r)) for i in range(r)))

totals=[0,0,0,0]
for r in range(1,9):
    words=0
    counters=[0,0,0]
    for tail in product(range(r),repeat=7):
        w=(0,*tail)
        if len(set(w))!=r:
            continue
        if any((u:=w if sign==1 else w[::-1])[k:]+u[:k]<w for k in range(8) for sign in (1,-1)):
            continue
        words+=1
        examine(w,r,counters)
    ref=lock["counts"][r-1]
    assert (words,counters[0],sum(counters[1:]))==(ref["words"],ref["states"],ref["terminal"]),(r,words,counters,ref)
    print(r,words,counters,flush=True)
    totals=[a+b for a,b in zip(totals,[words,*counters])]
assert totals==[34274,44473,1599,182]
print("All exact angular sections checked by coordinate-support nullspaces.",totals)
