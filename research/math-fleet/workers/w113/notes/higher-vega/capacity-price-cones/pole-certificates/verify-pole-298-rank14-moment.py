"""Independently check the original conditional half policies and the ambient collar."""
from fractions import Fraction
from pathlib import Path
import gzip
import json
import sys

F = Fraction
source, certs = map(Path, sys.argv[1:])
original = json.loads((source / "original.json").read_bytes())
parent = json.loads(gzip.decompress((certs / "pole-298-final49-equality.json.gz").read_bytes()))
packet = json.loads((certs / "pole-298-rank14-moment.json").read_bytes())
ids = parent["root"]["rays"]
assert len(ids) == len(set(ids)) == 49 and packet["rays"] == ids
v = [original["V"][i] for i in ids]
mass = list(map(sum, v))
graph = original["G"]
X, Y, Z, T, L, B = [9, 11, 14], [13], [6, 7], [8, 12, 15], [0, 1, 2], [3, 4, 5]
H = L + B + [10]
I, J, K = X + Y, X + Z, Z + T
for n, sites in [(15, I), (10, J), (13, K)]:
    assert graph[n] == sum(1 << i for i in sites)
assert all(graph[i] >> j & 1 == 0 for sites in [I, J, K, L, B, H[-1:] + L, H[-1:] + B] for i in sites for j in sites)
assert all(graph[13] >> j & 1 == int(j in Z + T) for j in Z + T + H)
assert all(graph[10] >> j & 1 == int(j in X + Z) for j in X + Y + Z + T + H)
assert not any(graph[i] >> j & 1 and graph[j] >> k & 1 and graph[k] >> i & 1
               for i in range(16) for j in range(16) for k in range(16))
def weight(row, subset):
    return sum(row[i] for i in subset)
defect = []
for w, m in zip(v, mass):
    a = weight(w, I)
    assert a == weight(w, J) == weight(w, K)
    assert 5*a <= 2*m and 2*weight(w, L) <= m-2*a and 2*weight(w, B) <= m-2*a
    assert 5*weight(w, Y) >= 2*m - 5*(m-2*a)
    defect.append(2*m - 5*a)
controls = parent["root"]["policies"]
assert len(controls) == len(packet["conditional"]) == 15
replaced = packet["original"]
assert replaced == [10631, 11157, 11484]
positions = [ids.index(i) for i in replaced]
d = packet["denominator"]
assert isinstance(d, int) and d > 0
total = len(controls)*d
cost = [[0]*(i+1) for i in range(len(ids))]
policies = 0
for base, variants in zip(controls,packet["conditional"]):
    assert sum(r for r, _ in variants) == d
    for r, replacements in variants:
        assert type(r) is int and r > 0 and len(replacements) == 3
        halves = list(base)
        for i, z in zip(positions, replacements):
            halves[i] = z
        for w, m, h in zip(v, mass, halves):
            assert len(h) == 16 and sum(h) == m
            assert all(type(t) is int and 0 <= t <= 2*b for t,b in zip(h,w))
        a = [[sum(h[j] for j in range(16) if g >> j & 1) for g in graph] for h in halves]
        for i, h in enumerate(halves):
            for j in range(i+1):
                cost[i][j] += r*sum(x*y for x,y in zip(h,a[j]))
        policies += 1
residual = [[4*total*mass[i]*mass[j]-25*q for j,q in enumerate(row)]
            for i,row in enumerate(cost)]
assert all(min(row) >= 0 for row in residual)
c = min(F(q,8*total*defect[i]*defect[j]) for i,row in enumerate(residual)
        for j,q in enumerate(row) if defect[i]*defect[j])
assert c == F(packet["coefficient"]) and 0 < c <= 1
e, b, r0, s0 = F(1,25000), F(1,175), F(1,10), F(1,5)
gamma = 2*c*e*e
assert gamma/2 <= e*e and 2*(e+5*e*e) <= 3*e and 10*e*e <= e
budget = (r0+e)*(s0+e)-F(1,50)+e*e
m = F(16,5)
assert ((s0+e)/r0+F(1,10))*budget < m*e*(s0-3*e)
assert budget < b*b and 20*m*e < b < r0 and r0 > 20*m*e
assert (r0+e)*(s0+2*e+m*e)-b*b < F(1,50)-e*e
lower = min(s0-3*e-3*b, s0-2*e, s0-2*e-2*b, s0-6*b)
assert lower == F(29,175) and lower-gamma > F(19,115)
print(json.dumps(dict(generators=len(ids), conditional_physical_outcomes=policies,
                      exact_quadratic_positions=sum(map(len,cost)),
                      deficit_coefficient=str(c), physical_tube_TV=str(gamma),
                      minimum_core_mass_before_transport=str(lower)),indent=2))
