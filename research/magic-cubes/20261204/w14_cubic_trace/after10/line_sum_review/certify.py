"""Audit archived certificates and every layout on each archived eight-root set."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, isqrt
from pathlib import Path
import json

repo = Path(__file__).resolve().parents[3]
source = repo / "root/line_sum"


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def support(n):
    p = 2
    result = set()
    while p*p <= n:
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        result.add(n)
    return result


def unit(x, p):
    d = 0
    while x % p == 0:
        d += 1
        x //= p
    return d, x


def local_witnesses():
    record = json.loads((source / 'triad26_local.json').read_text())
    ds = tuple(record['classes'])
    all_primes = set.union(*(support(n) for n in ds))
    all_primes |= {p for p in range(2, 501) if prime(p)}
    rows = record['certificates']
    assert sorted(all_primes) == sorted(r[0] for r in rows) == record['finite_primes']
    for p, *roots in rows:
        assert min(roots) > 0 and len(set(roots)) == 3
        for i, d in enumerate(ds):
            r = Fraction(roots[i]**3 + roots[(i+1)%3]**3, d)
            e, a = unit(r.numerator, p)
            h, b = unit(r.denominator, p)
            assert (e-h) % 3 == 0
            m = 3**6 if p == 3 else p
            z = next(x for x in range(1, m) if (b*x**3 - a) % m == 0)
            if p != 3:
                correction = (a-b*z**3)//p * pow(3*b*z*z, -1, p)
                assert (b*(z+p*correction)**3 - a) % (p*p) == 0
    return len(rows), 3*len(rows)


@cache
def cubes(m):
    return frozenset(x**3 % m for x in range(m))


@cache
def allowed(m,p,sets):
    rows = cubes(m)
    aa,bb,cc = sets
    for y,z in product(rows,repeat=2):
        if (y+z)%m not in bb:
            continue
        if any((x+y)%m in aa and (x+z)%m in cc and (x%p or y%p or z%p) for x in rows):
            return True
    return False


def screen():
    record = json.loads((source / 'twist_screen.json').read_text())
    ranks = {int(d):r for d,r in record['ranks'].items()}
    support_dict = {d:support(d) for d in ranks}
    assert len(record['rows'])==969
    keys=set()
    passes = Counter()
    candidate=None
    for row in record['rows']:
        ds=tuple(row['classes'])
        assert len(ds)==3 and ds==tuple(sorted(ds)) and ds not in keys
        keys.add(ds)
        assert sum(ranks[d] for d in ds)==row['total_rank']
        bad=False
        for i,j,k in [(0,1,2),(1,2,0),(2,0,1)]:
            for p in support_dict[ds[i]]&support_dict[ds[j]]:
                if p==2:
                    continue
                q=9 if p==3 else p
                if ds[k]%p==0 or 2*pow(ds[k],-1,q)%q not in cubes(q):
                    bad=True
        if not bad:
            for q,p in [(64,2),(81,3),(49,7),(13,13),(19,19),(31,31),(37,37),(61,61),(73,73)]:
                sets=tuple(sorted(tuple(sorted({d*c%q for c in cubes(q)})) for d in ds))
                if not allowed(q,p,sets):
                    bad=True
                    break
        assert bool(row['excluded'])==bad
        if not bad:
            passes[row['total_rank']]+=1
            if row['total_rank']==26:
                candidate=ds
    assert max(passes)==26 and passes[26]==1
    return len(keys),sum(passes.values()),candidate


P = tuple(permutations(range(3)))
sym = set()
for rows, cols in product(P, repeat=2):
    sym.add(tuple(3*r+c for r in rows for c in cols))
    sym.add(tuple(3*c+r for r in rows for c in cols))


def orbit(matrix):
    return min(tuple(matrix[i] for i in action) for action in sym)


def arrangements(values):
    # Reorder complete rows 1,2; order columns by the first-row entries.
    sums = defaultdict(list)
    for triple in combinations(values, 3):
        sums[sum(triple)].append(triple)
    ans = set()
    for target, triples in sums.items():
        for first, second in combinations(triples, 2):
            if set(first)&set(second):
                continue
            remaining = set(values)-set(first)-set(second)
            missing = target-sum(remaining)
            if missing<=0 or missing in values:
                continue
            for mid in permutations(second):
                last = tuple(target-v-w for v,w in zip(first,mid))
                if set(last) == remaining|{missing}:
                    ans.add(orbit(first+mid+last))
    return ans


def layout_inventory():
    lines = (source/'sum_atlas60000.log').read_text().splitlines()
    layout_counts=Counter()
    for line in lines:
        if not line.startswith('eight '):
            continue
        vals = [int(x)**3 if x!='?' else 0 for x in line.split()[1:]]
        old = sorted(v for v in vals if v)
        j=vals.index(0)
        vals[j] = sum(vals[:3])-sum(vals[(j//3)*3:(j//3)*3+3])
        layouts=arrangements(old)
        assert orbit(vals) in layouts
        layout_counts[len(layouts)]+=1
    assert sum(layout_counts.values())==119
    return dict(layout_counts)


def axis_metadata():
    idx=(0,7,5,8,3,1,4,2,6)
    assert len(sym)==72 and {tuple(idx.index(g[a]) for a in idx) for g in sym}==sym
    lines=[line for line in (source/'sum_atlas60000.log').read_text().splitlines() if line.startswith('eight ')]
    result={}
    for bound in (7,21):
        j=json.loads((source/f'near_axis{bound}.json').read_text())
        assert {(r['seed'],r['transpose']) for r in j['runs']} == set(product(range(119),range(2)))
        assert len(j['runs'])==238 and j['total_vectors']==238*(2*bound+1)**3 and j['wins']==0
        final=0
        totals=Counter()
        for run in j['runs']:
            old=[0 if x=='?' else int(x)**3 for x in lines[run['seed']].split()[1:]]
            missing=old.index(0)
            old[missing]=sum(old[:3])-sum(old[missing//3*3:missing//3*3+3])
            vals=[old[k] for k in idx]
            hole=idx.index(missing)
            if run['transpose']:
                vals=[vals[3*c+r] for r in range(3) for c in range(3)]
                hole=3*(hole%3)+hole//3
            h=hole//3
            lo,hi=sorted((r for r in range(3) if r!=h),key=lambda r:vals[3*r])
            k=int(run['K'])
            delta=int(run['delta'])
            assert all(vals[3*hi+c]-vals[3*lo+c]==k>0 and vals[3*h+c]-vals[3*lo+c]==delta for c in range(3))
            ps=run['primes']
            assert len(ps)==32==len(set(ps)) and all(prime(p) and p%3==1 and k%p for p in ps)
            assert run['controls']==2*len(ps)
            counts=run['counts']
            assert len(counts)==len(ps) and all(v>=w for v,w in zip([(2*bound+1)**3]+counts,counts))
            assert counts[-1]==sum(run['exact'].values()) and not run['wins']
            final+=counts[-1]
            totals.update(run['exact'])
        result[bound]=[j['total_vectors'],final,dict(sorted(totals.items()))]
    return result


if __name__=='__main__':
    print("Complete local certificate census and lifted unit equations",local_witnesses())
    print("Class-triplet census, passes, top member",screen())
    print("Number of layouts modulo row/column permutations and transpose, by eight-root set",layout_inventory())
    print("Compatibility of all layouts and both coefficient-box receipts",axis_metadata())
