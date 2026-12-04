"""Independent Cartesian-vector replay and integer gcd graph audit."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import isqrt, prod, gcd
from pathlib import Path
import gzip, hashlib, json

D = Path(__file__).resolve().parent


def plus(p, q, a2, a4):
    if p is None:
        return q
    if q is None:
        return p
    u,v = p
    x,y = q
    if u == x and v+y == 0:
        return None
    slope = (y-v)/(x-u) if u != x else (3*u*u+2*a2*u+a4)/(2*v)
    z = slope*slope-a2-u-x
    return z, -(v+slope*(z-u))


def graph(xs, roots):
    counts = []
    for pole in [None,*roots]:
        if pole is None:
            rr, pp = roots, xs
        else:
            rr = [Q(0),*[1/(r-pole) for r in roots if r != pole]]
            pp = {Q(0),*[1/(x-pole) for x in xs if x != pole]}
        for sign in (1,-1):
            low, high = min(sign*r for r in rr), max(sign*r for r in rr)
            ds = [sign*x-low for x in pp if sign*x > high]
            spread = high-low
            edges = 0
            for u,v in combinations(ds,2):
                numerator = gcd(u.numerator,v.numerator)
                denominator = u.denominator*v.denominator//gcd(u.denominator,v.denominator)
                edges += numerator*spread.denominator > spread.numerator*denominator
            counts.append({'pole':str(pole),'sign':sign,'exterior':len(ds),'edges':edges})
    return counts


def check(t):
    row = json.loads((D/f't{t}.json').read_text())
    a2,a4 = map(Q,[-2*row['source_coefficients'][1],
                  row['source_coefficients'][1]**2-4*row['source_coefficients'][2]])
    roots = list(map(Q,row['target_roots']))
    images = [tuple(map(Q,p)) for p in row['image_points']]
    multiples = []
    for p in images:
        assert p[1]**2 == prod(p[0]-r for r in roots)
        ds = {0:None}
        q = None
        for k in range(1,5):
            q = plus(q,p,a2,a4)
            ds[k] = q
            ds[-k] = (q[0],-q[1])
        multiples.append(ds)
    xs, vectors = set(), 0
    for vv in product(range(-4,5),repeat=4):
        if sum(map(abs,vv)) > 4:
            continue
        vectors += 1
        p = None
        for ds,k in zip(multiples,vv):
            p = plus(p,ds[k],a2,a4)
        for T in [None,*[(r,Q(0)) for r in roots]]:
            q = plus(p,T,a2,a4)
            if q is not None:
                assert q[1]**2 == prod(q[0]-r for r in roots)
                xs.add(q[0])
    assert vectors == 321
    raw = gzip.decompress((D/f't{t}-points.tsv.gz').read_bytes())
    assert hashlib.sha256(raw).hexdigest() == row['points_uncompressed_sha256']
    archived = {Q(s) for s in raw.decode().splitlines()[1:]}
    assert xs == archived and len(xs) == row['finite_abscissas']
    gg = graph(xs,roots)
    assert [g['edges'] for g in gg] == [c['edges'] for c in row['normalization']['charts']]
    assert not any(g['edges'] for g in gg)
    c4 = 16*(a2*a2-3*a4)
    factors = row['discriminant_factors']
    disc = 16*prod((r-s)**2 for r,s in combinations(roots,2))
    assert prod(int(p)**e for p,e in factors.items()) == disc
    # These small prime factors are verified by trial division, independently of SymPy.
    for ps in factors:
        p = int(ps)
        assert p >= 2 and all(p%d for d in range(2,isqrt(p)+1))
    nodal = [int(p) for p in factors if int(p)!=2 and c4%int(p)]
    assert nodal == row['odd_nodal_primes']
    assert prod(nodal) == row['conductor_divisor'] >= 500000
    return {'t':t,'signed_vectors':vectors,'points':len(xs),'charts':gg,
            'conductor_divisor':prod(nodal),'point_set_replayed':True}


if __name__ == '__main__':
    reports = [check(t) for t in range(2,9)]
    # The graph must permit the established five-positive-input example.
    abc = (1,5,26)
    known = [1,4,24,97,17480760]
    assert all(isqrt(prod(a*x+1 for a in abc))**2 == prod(a*x+1 for a in abc) for x in known)
    control = graph(set(map(Q,known)),[Q(-1,a) for a in abc])
    assert control[0]['edges'] == 10
    out = {'cases':reports,'known_five_positive_control':{'abc':abc,'x':known,'charts':control},
           'outcome':'All seven exact finite pools match and have zero necessary pair edges; no sixth witness.'}
    (D/'audit.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'cases':len(reports),'points':sum(r['points'] for r in reports),
                      'signed_vectors':sum(r['signed_vectors'] for r in reports),
                      'positive_control_edges':control[0]['edges']}))
