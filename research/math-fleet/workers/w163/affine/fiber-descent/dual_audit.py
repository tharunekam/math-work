"""Dual GF(2) universal-feasibility audit. Research only.
Run python3 dual_audit.py. No third-party dependencies.
"""
from itertools import combinations
from random import Random
import json

def rank(rows):
    p = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k in p: x ^= p[k]
            else:
                p[k] = x
                break
    return len(p)

def test(A, m, affine=True):
    A = sorted(A)
    edges = {e:i for i,e in enumerate(combinations(A,2))}
    d, eq = {}, []
    for a,b,c in combinations(A,3):
        row = (1<<edges[a,b]) ^ (1<<edges[a,c]) ^ (1<<edges[b,c])
        line = tuple(sorted((a^b,a^c,b^c)))
        if line in d: eq.append(row ^ d[line])
        else: d[line] = row
    dp, deps = {}, []
    for (a,b),i in edges.items():
        u = a^b
        j = u.bit_length()-1
        x = a if not (a>>j&1) else b
        key, v = ((1<<m)|x if affine else 1), 1<<i
        p = dp.setdefault(u,{})
        while key:
            k = key.bit_length()
            if k in p: key ^= p[k][0]; v ^= p[k][1]
            else:
                p[k] = (key,v)
                break
        if key == 0: deps.append(v)
    pp, cycles, ev = {}, [], list(edges)
    for v in deps:
        row, boundary = v, 0
        while row:
            j = (row&-row).bit_length()-1
            row &= row-1
            a,b = ev[j]
            boundary ^= (1<<a) ^ (1<<b)
        while boundary:
            k = boundary.bit_length()
            if k in pp: boundary ^= pp[k][0]; v ^= pp[k][1]
            else:
                pp[k] = (boundary,v)
                break
        if boundary == 0: cycles.append(v)
    r = rank(eq)
    r2 = rank(eq+cycles)
    return dict(n=len(A),m=m,translation_rank=r,affine_cycle_dim=len(cycles),
                gap=r2-r,dependencies=len(deps))

def audit(affine=True):
    rng = Random(163)
    stats, maxc, best, counts = {}, None, None, 0
    def check(A,m,tag):
        nonlocal maxc,best,counts
        r=test(A,m,affine)
        counts+=1
        st=stats.setdefault(tag,[0,0,0])
        st[0]+=1
        st[1]+=r['affine_cycle_dim']>0
        st[2]+=r['gap']>0
        if maxc is None or r['affine_cycle_dim']>maxc['affine_cycle_dim']:
            maxc={**r,'tag':tag,'A':sorted(A)}
        if r['gap'] and best is None:
            best={**r,'tag':tag,'A':sorted(A)}
    for m in range(4,9):
        N=1<<m
        for k in range(2,min(m,4)+1):
            A=[x for x in range(N) if x.bit_count()<=k]
            if len(A)<=65: check(A,m,'hamming_ball')
        for i in range(60):
            n=rng.randint(10,min(45,N))
            check(rng.sample(range(N),n),m,'random')
            A=set()
            for j in range(rng.randrange(2,9)):
                d=rng.randrange(1,4)
                b=rng.randrange(N)
                sub=[b]
                for l in range(d):
                    u=rng.randrange(N)
                    sub += [x^u for x in sub]
                A.update(sub)
            if len(A)<=65: check(A,m,'union_flats')
            n=rng.randint(6,min(45,N//2))
            mask=rng.randrange(1<<((m-1)*(m-2)//2))
            pairs=list(combinations(range(m-1),2))
            def h(x):
                return sum(((x>>a)&(x>>b)&(mask>>i)&1)
                           for i,(a,b) in enumerate(pairs))%2
            A=[x|(h(x)<<(m-1)) for x in rng.sample(range(N//2),n)]
            check(A,m,'quadratic_graph')
    return {'count':counts,'stats':stats,'largest_cycle_space':maxc,
            'first_gap':best}

if __name__ == '__main__':
    import sys
    print(json.dumps(audit(affine='--constant' not in sys.argv),indent=2))
