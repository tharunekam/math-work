"""Replay the remaining deep-cell projections from prime/phase certificates."""
from base64 import b64decode
from itertools import product
import json
from math import gcd, isqrt
from pathlib import Path
import sys

from stripe_720_closed import checked_rows
from stripe_720_hierarchy import image

sys.set_int_max_str_digits(1000000)
base = Path(__file__).resolve().parent
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 59)

def factors(n):
    out = []
    for p in primes:
        h = 1
        while n % p == 0:
            h *= p
            n //= p
        if h > 1:
            out.append((p, h))
    assert n == 1
    return out

def read(name):
    return json.loads((base / name).read_text())

def decoded(name):
    raw = iter(b64decode((base / name).read_text().strip(), validate=True))
    def nat():
        value, unit = 0, 1
        while True:
            digit = next(raw)
            value += (digit % 128) * unit
            if digit < 128:
                return value
            unit *= 128
    p = 0
    phases = []
    for _ in range(nat()):
        delta = nat()
        assert delta > 0
        p += delta
        phases.append((p, nat() - 1, nat()))
    cases = [(nat(), nat()) for _ in range(nat())]
    assert next(raw, None) is None
    return phases, cases

def restrict(rays, x, y, prime=19):
    return [[t for t in ray if t[0] != prime] for ray in rays
            if all((a*x+b*y-c) % n == 0 for p,n,a,b,c in ray if p == prime)]

def check_projection(eligible, H, label):
    if [] not in eligible:
        margins = []
        for prime in primes:
            if prime==19:
                continue
            unary=[v[0] for v in eligible if len(v)==1 and v[0][0]==prime]
            n=max((v[1] for v in unary),default=1)
            s=gcd(n,H)
            good={(u%s,v%s) for u,v in product(range(n),repeat=2)
                  if all((a*u+b*v-c)%t!=0 for _,t,a,b,c in unary)}
            margins.append((s,good))
        tests=[v for v in eligible if len(v)>1 and all(H%w[1]==0 for w in v)]
        for u,v in product(range(H),repeat=2):
            assert any((u%s,v%s) not in G for s,G in margins) or any(
                all((a*u+b*v-c)%t==0 for _,t,a,b,c in ray) for ray in tests),(label,H,u,v)

z = read('stripe-720-first-fresh.json')
k,l,B,C,D = z['source']
modulus = int(z['modulus'])
period = int(read('stripe-720-power-grids.json')['period'])
rows = read('stripe-720-density.json')['rows']
for stage in read('stripe-720-closed-cells.json')['extensions']:
    rows += checked_rows(stage)
rows += read('stripe-720-hierarchy.json')['extra_rows'] + [v['row'] for v in z['extensions']]
assert len(rows) == 1431
rays = [[(p,h,a%h,b%h,c%h) for p,h in factors(n)] for n,a,b,c in image(rows,z['source'])]
orig = [(x,y) for x,y in product(range(19),repeat=2) if [] not in restrict(rays,x,y)]
assert len(orig) == 43
used, closed = set(), set()
packets = [(p, None, None) for p in sorted(base.glob('deep-19-v*.b64'))]
for path in sorted(base.glob('deep-19-*-case-*.b64')):
    prefix, first, secondary, marker, parent = path.stem.split('-')
    assert (prefix, first, marker) == ('deep', '19', 'case')
    secondary = int(secondary)
    assert secondary in primes and secondary != 19
    packets.append((path, secondary, int(parent)))

# All certificates refer to the same CRT multiplier. A later packet's
# fixed phases can establish coverage for a packet earlier in filename order.
case_tables = []
for packet, secondary, parent in packets:
    phases, cases = decoded(packet.name)
    for p, phase19, c in phases:
        assert p not in used and modulus % p and all(p%i for i in range(2,isqrt(p)+1))
        used.add(p)
        assert pow(2,period,p) == pow(3,period,p) == 1
        a,b = pow(2,B,p),pow(2,C,p)*pow(3,D,p)%p
        order = gcd(period,p-1)
        for prime,_ in factors(order):
            while order%prime == 0 and pow(a,order//prime,p) == pow(b,order//prime,p) == 1:
                order //= prime
        mixed = order%19 == 0
        h = order//19 if mixed else order
        assert h>1 and h%19 and 0<=c<h and ((0<=phase19<19) if mixed else phase19==-1)
        aa,bb = pow(a,19 if mixed else 1,p),pow(b,19 if mixed else 1,p)
        generator = bb
        for _ in range(h):
            if all(pow(generator,h//r,p)!=1 for r,_ in factors(h)):
                break
            generator = generator*aa%p
        logs = {pow(generator,i,p):i for i in range(h)}
        assert len(logs)==h and pow(generator,h,p)==1
        A,E = logs[aa],logs[bb]
        ray = [(r,n,A%n,E%n,c%n) for r,n in factors(h)]
        if mixed:
            u,v = pow(a,h,p),pow(b,h,p)
            if u==1:
                assert v!=1
                X,Y=0,1
            else:
                X,Y=1,next(j for j in range(19) if pow(u,j,p)==v)
            ray.append((19,19,X,Y,phase19))
        rays.append(ray)
    case_tables.append((packet, secondary, parent, cases, len(phases)))

for packet, secondary, parent, cases, count in case_tables:
    if parent is None:
        for i,H in cases:
            assert i not in closed and 0<=i<len(orig) and H>0 and H%19
            check_projection(restrict(rays,*orig[i]),H,i)
            closed.add(i)
    else:
        assert parent not in closed and 0<=parent<len(orig)
        local = restrict(rays,*orig[parent])
        levels = dict(cases)
        # A single residue fixes every test at this secondary prime.
        assert all(n == secondary for ray in local for p,n,a,b,c in ray if p == secondary)
        square = secondary**2
        assert len(levels) == len(cases)
        assert all(0 <= j < square and H > 0 and H % secondary and H % 19 for j,H in cases)
        for j in range(square):
            x,y = divmod(j,secondary)
            check_projection(restrict(local,x,y,secondary),levels.get(j,1),(parent,j))
        closed.add(parent)
    print(packet.name, count, 'new primes;', len(closed), 'of 43 eliminated')
print('Residual positions', [(i,v) for i,v in enumerate(orig) if i not in closed])
