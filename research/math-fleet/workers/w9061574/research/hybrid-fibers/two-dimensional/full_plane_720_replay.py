from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from math import gcd
import hashlib
import json
import sys

import numpy as np

from stripe_720_common_pencils import sieve, primitive_rows
from stripe_720_cell_assignments import baseline

here = Path(".")
sys.set_int_max_str_digits(1000000)
A = int(json.loads((here/"stripe-720-first-fresh.json").read_text())["modulus"])
L = int(json.loads((here/"stripe-720-power-grids.json").read_text())["period"])
least, primes = sieve(5000000)
roster = primitive_rows(primes, least, A, L)
exterior = []
for q, rows in roster.items():
    seen = set()
    for p, direction in rows:
        if direction in seen:
            continue
        seen.add(direction)
        a, b, order = pow(2, q, p), pow(3, q, p), 1440
        for factor in (2, 3, 5):
            while order % factor == 0 and pow(a, order//factor, p) == pow(b, order//factor, p) == 1:
                order //= factor
        gen = b
        while any(pow(gen, order//factor, p) == 1 for factor in (2,3,5) if order % factor == 0):
            gen = gen*a % p
        logs = {pow(gen, i, p): i for i in range(order)}
        U, V = logs[a], logs[b]
        exterior.append((q,p,direction,order,U,V,267*U%order))
assert len(exterior) == 73147
encoded = "".join(" ".join(map(str,row))+"\n" for row in sorted(exterior,key=lambda row: row[1]))
assert hashlib.sha256(encoded.encode()).hexdigest() == "f7dec455cf9aee24955baf462099fda381df4f3f4141fe3a74817bcdd1f7565e"
_, G = baseline(here)
primary = {2,3,5,7,11,13,17,19,23,29,31,37,59}
T, S, W = 720, 2**28, 2**32
n = T*T
coords = np.arange(n)
x, y = coords//T, coords%T
live = np.full(n,S,dtype=np.int64)
for p,e,a,b,c,g in G:
    if T%e == 0:
        live[(a*x+b*y-c)%e == 0] = 0
assert np.count_nonzero(live) == 208616
small = defaultdict(list)
large = defaultdict(int)
for q,p,d,h,a,b,c in exterior:
    if T%h:
        continue
    if q <= 2000:
        small[q].append((h,a,b,c))
    else:
        large[h,a,b,c] += W//(q+1)
def residues(h,a,b,c):
    z = np.arange(h)
    mask = (a*z[:,None]+b*z[None,:]-c)%h == 0
    return np.tile(mask,(T//h,T//h)).ravel()
for q, conditions in small.items():
    ct = np.zeros(n,dtype=np.int32)
    for args in conditions:
        ct += residues(*args)
    hit = np.where(ct != 0,1+ct*(q-1),0)
    live = (live*(q*q-hit)+q*q-1)//(q*q)
byq = defaultdict(lambda: defaultdict(list))
for p,e,a,b,c,g in G:
    h = gcd(e,T)
    q = e//h
    if q not in primary:
        continue
    U,V = a*(T//h)%q, b*(T//h)%q
    f = pow(V or U,-1,q)
    direction = U*f%q if V else -1
    byq[q][direction].append((h,a,b,c,f))
pc = np.array([v.bit_count() for v in range(256)],dtype=np.uint8)
for q,by_direction in byq.items():
    counts = []
    for conditions in by_direction.values():
        bits = np.zeros((n,8),dtype=np.uint8)
        for h,a,b,c,f in conditions:
            u = c-a*x-b*y
            idx = np.flatnonzero(u%h == 0)
            v = (u[idx]//h*f)%q
            bits[idx,v//8] |= (1<<(v%8)).astype(np.uint8)
        counts.append(pc[bits].sum(axis=1,dtype=np.int64))
    vals = np.sort(np.array(counts+[np.zeros(n,dtype=np.int64)]),axis=0)
    ss,sq = vals.sum(axis=0),(vals*vals).sum(axis=0)
    fac = np.minimum((q-vals[-1])*(q-vals[-2]),q*q-ss*q+(ss*ss-sq)//2)
    live = (live*fac+q*q-1)//(q*q)
assert int(live.sum()) == 23163103668450
mass = np.zeros(n,dtype=np.int64)
for args,v in large.items():
    mass[residues(*args)] += v
v = 6*W**3
total = 0
for h,s in zip(live.tolist(),mass.tolist()):
    if h:
        den = v+6*s*W*W+3*s*s*W+s**3
        total += (h*v+den-1)//den
bound = 1-Fraction(total,n*S)
assert bound == Fraction(1240889526379,1449551462400)
print("Whole-plane density lower bound",bound)
