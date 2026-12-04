"""Finite exact pilot of Elkies' rank-four Z/4 K3 and its split 2-isogeny.

Source: Dujella--Peral, Construction of High Rank Elliptic Curves, section 4,
https://dujella.github.io/pdf/DujellaPeralConstruction.pdf, page 6.
No completeness claim about rational or integral points is made.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from math import isqrt, prod
import gzip, hashlib, json, sys, time
from sympy import factorint

D = Path(__file__).resolve().parent
I = D.parent / 'independent-route'
sys.path.insert(0, str(I))
from cremona_generators import add, visit
from gcd_cliques import compute
sys.path.insert(0, str(D.parent / 'isogeny-transport'))
from transport import rubinstein


def square(q):
    q = F(q)
    if q < 0:
        return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    return F(n, d) if n*n == q.numerator and d*d == q.denominator else None


def run(t, radius=4):
    started = time.monotonic()
    a = (8*t-1)*(32*t+7)
    b = 8*(t+1)*(15*t-8)*(31*t-7)
    A, B = a*a-8*b, 16*b*b
    roots = sorted(map(F, [0, a*a-16*b, a*a]))
    assert len(set(roots)) == 3
    targetA, targetB = -2*A, A*A-4*B
    assert targetA == -sum(roots)
    assert targetB == sum(x*y for x,y in combinations(roots,2))
    source_xs = [
        -361*(t+1)*(31*t-7),
        -4*(t+1)*(15*t-8)*(16*t-7)**2,
        -16*(t+1)*(8*t+7)**2*(15*t-8),
        4*(15*t-8)*(16*t+1)**2*(31*t-7),
    ]
    source_points, images = [], []
    for n in source_xs:
        x = F(n)
        y = square(x*(x*x+A*x+B))
        assert y is not None and y != 0 and x != 0
        u, v = x+A+B/x, y*(1-B/x**2)
        assert v*v == prod(u-r for r in roots)
        assert square(u) is not None
        source_points.append([str(x), str(y)])
        images.append((u,v))
    # This finite L1 ball includes every signed coefficient vector modulo P -> -P,
    # and is completed under all four rational 2-torsion translations.
    two = [None, *[(r,F(0)) for r in roots]]
    points = visit(images, radius, F(targetA), F(targetB), [None], two, 1000000)
    assert all(square(prod(x-r for r in roots)) is not None for x in points)
    raw = ('x\n'+'\n'.join(map(str,sorted(points)))+'\n').encode()
    with (D/f't{t}-points.tsv.gz').open('wb') as f:
        with gzip.GzipFile(filename='', mode='wb', fileobj=f, mtime=0) as z:
            z.write(raw)
    corpus = rubinstein(roots)
    assert not corpus['same_j'], 'Do not silently repeat an existing curve'
    c4 = 16*(targetA*targetA-3*targetB)
    disc = 16*prod((x-y)**2 for x,y in combinations(roots,2))
    assert disc.denominator == 1
    disc_factors = factorint(disc.numerator)
    nodal = [int(p) for p in disc_factors if p != 2 and c4 % p != 0]
    conductor_divisor = prod(nodal)
    report = compute([], points, roots=roots, minimum=4)
    found = [m for c in report['charts'] for m in c['found']]
    out = {
        'source_url':'https://dujella.github.io/pdf/DujellaPeralConstruction.pdf',
        'source_page':6, 'parameter':t, 'a':a, 'b':b,
        'source_coefficients':[1,A,B,0],
        'target_roots':list(map(str,roots)),
        'source_points':source_points,
        'image_points':[[str(x),str(y)] for x,y in images],
        'radius_l1':radius, 'torsion_closed':True, 'bit_filter_effective':False,
        'finite_abscissas':len(points),
        'max_coordinate_bits':max(max(x.numerator.bit_length(),x.denominator.bit_length()) for x in points),
        'points_uncompressed_sha256':hashlib.sha256(raw).hexdigest(),
        'rubinstein':corpus,
        'discriminant_factors':{str(p):int(e) for p,e in disc_factors.items()},
        'odd_nodal_primes':nodal, 'conductor_divisor':conductor_divisor,
        'outside_cremona_500000':conductor_divisor >= 500000,
        'normalization':report,
        'has_six':any(len(m['x'])>=6 for m in found),
        'elapsed_seconds':round(time.monotonic()-started,3),
        'scope':'Only the displayed finite L1 point pool, not the full Mordell-Weil group or all integral points.'
    }
    (D/f't{t}.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({'t':t,'points':len(points),'maxbits':out['max_coordinate_bits'],
                      'conductor_divisor':conductor_divisor,
                      'edges':sum(c['edges'] for c in report['charts']),
                      'four_cliques':sum(c['nodes'][-1] for c in report['charts']),
                      'models':found,'seconds':out['elapsed_seconds']}), flush=True)
    return out


if __name__ == '__main__':
    ts = list(map(int,sys.argv[1:])) or list(range(2,9))
    reports = [run(t) for t in ts]
    (D/'summary.json').write_text(json.dumps({
        'parameters':ts,'finite_abscissas':sum(r['finite_abscissas'] for r in reports),
        'has_six':any(r['has_six'] for r in reports),
        'all_rubinstein_j_new':all(not r['rubinstein']['same_j'] for r in reports),
        'outside_cremona':sum(r['outside_cremona_500000'] for r in reports),
        'elapsed_seconds':sum(r['elapsed_seconds'] for r in reports)
    },indent=2)+'\n')
