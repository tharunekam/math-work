"""Independently check the two reflected seeds and every residual radial scale."""
import importlib.util
import json
from math import gcd
from pathlib import Path
import sys


def verify_ray(data, base, fields):
    a, b = data['a'], data['b']
    center = data['center']
    assert a >= 1 and b >= 1 and gcd(a,b) == 1
    primes = data['exceptional_primes']
    assert sorted(set(primes)) == primes and all(map(base.is_prime, primes))
    assert base.smooth(2*a*b*abs((center-1)*(center+1)), primes)
    seeds = set()
    for scale in (center-1, center+1):
        indices = (0, a*scale, (a+b)*scale)
        bottom = min(indices)
        seeds.add(sum(2**(i-bottom) for i in indices))
    assert seeds == set(data['seeds'])
    must = set()
    for d in seeds:
        p = 2
        while 2**p < (2*(d-3)**2*(d-5)+9)**2:
            if base.is_prime(p) and p not in primes:
                must.add((p,d))
            p += 1
    got = {(r['degree'],r['d']) for r in data['seed_rows']}
    assert must == got and len(must) == len(data['seed_rows'])
    xs = base.pell_rows(primes)
    assert xs == data['pell_indices']
    scales = {t for x in [0, 1, *xs] for t in (center-x,center+x) if t > 0}
    if a == 2 and b == 1:
        scales.discard(1)
    assert len(scales) == len(data['residuals'])
    count = 0
    for r in [*data['seed_rows'], *data['residuals']]:
        p, modulus = r['degree'], int(r['modulus'])
        if (p,modulus) not in fields:
            fields[p,modulus] = base.Field(p,modulus)
        F = fields[p,modulus]
        order = 2**p-1
        if 'scale' in r:
            t = r['scale']
            scales.remove(t)
            assert (a*b*t) % p
            d = 1+(pow(2,a*t,order)+pow(2,(a+b)*t,order))%order
            assert d == r['reduced_exponent']
        else:
            d = r['d']
        points = {int(x)^bit for x in r['representatives'] for bit in (0,1)}
        assert len(points) == 6
        for x in points:
            assert F.power(x,d)^F.power(x^1,d) == int(r['output'])
            derivative = 1+(d-2)%order
            assert F.power(x,derivative) != F.power(x^1,derivative)
        count += len(points)
    assert not scales
    return {'gaps':[a,b], 'seed_rows':len(must), 'residual_rows':len(data['residuals']),
            'largest_pell_index':xs[-1], 'physical_input_checks':count}


def check_all(rows,base):
    fields = {}
    out = [verify_ray(row,base,fields) for row in rows]
    expected = {(a,s-a) for s in range(2,9) for a in range(1,s) if gcd(a,s)==1}
    assert [tuple(r['gaps']) for r in out] and {tuple(r['gaps']) for r in out} == expected
    assert len(out) == len(expected)
    return {'rays':out,'ray_count':len(out),'seed_rows_including_reflections':sum(r['seed_rows'] for r in out),
            'residual_scales':sum(r['residual_rows'] for r in out),
            'physical_input_checks_including_reflections':sum(r['physical_input_checks'] for r in out)}


if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    spec = importlib.util.spec_from_file_location('fixed_gaps', here/'verify.py')
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    rows = [json.loads(p.read_text()) for p in sorted((here/'rays').glob('ray-*.json'))]
    print(json.dumps(check_all(rows,base),indent=2))
