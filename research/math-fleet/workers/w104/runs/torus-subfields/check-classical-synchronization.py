"""Check compatible orbit tuples directly from integer exponents and exhibit a non-gluing tuple."""
from itertools import combinations
from math import gcd, lcm
from functools import cache


@cache
def canonical(d, n):
    M = (1 << n)-1
    x = d % M
    result = x
    for _ in range(1, n):
        x = (2*x) % M
        result = min(result, x)
    return result


@cache
def classical(n):
    h = n//2
    M = (1 << n)-1
    values = {canonical(M-1, n)}
    direct = []
    if h % 2:
        for k in range(1, h):
            if gcd(k,n) == 2:
                v = 1 << k
                direct.extend([v+1, v*v-v+1])
    elif h % 4 == 2:
        t = 1 << (h//2)
        direct.append(t*t+t+1)
    for e in direct:
        values.update((canonical(e,n), canonical(pow(e,-1,M),n)))
    return tuple(sorted(values))


def check(n, fields):
    # Enumerate all pairwise-compatible tuples, then compare the entire set with
    # the true global classical images. This stronger test includes all tuples
    # arising from a single ambient integer.
    local = [classical(s) for s in fields]
    joint = set()

    def search(chosen):
        i = len(chosen)
        if i == len(fields):
            joint.add(tuple(chosen))
            return
        for x in local[i]:
            if all(canonical(x,gcd(fields[i],fields[j])) ==
                   canonical(y,gcd(fields[i],fields[j])) for j,y in enumerate(chosen)):
                search([*chosen,x])

    search([])
    images = {tuple(canonical(x,s) for s in fields) for x in classical(n)}
    assert joint == images and len(images)==len(classical(n))
    print(f"dimension={n} local_fields={fields} compatible_orbit_tuples={len(joint)}")


for n, fields in [(180,[90,60,36]), (300,[150,100,60]), (420,[210,140,84,60]),
                  (270,[90,54]), (630,[210,126,90]), (2310,[770,462,330,210])]:
    check(n,fields)

# A particular unit passing every proper-even restriction but having no single
# classical representative on their joint modulus.
n = 2002
fields = [154,182,286]
local = [5,5,(1<<132)+(1<<156)]
mods = [(1<<k)-1 for k in fields]
for i,j in combinations(range(3),2):
    assert (local[i]-local[j]) % gcd(mods[i],mods[j]) == 0
assert all(canonical(x,k) in classical(k) for x,k in zip(local,fields))
residue, H = local[0], mods[0]
for x,modulus in zip(local[1:],mods[1:]):
    g = gcd(H,modulus)
    assert (x-residue) % g == 0
    multiplier = (((x-residue)//g)*pow(H//g,-1,modulus//g)) % (modulus//g)
    residue += H*multiplier
    H = lcm(H,modulus)
assert gcd(residue,H)==1
M = (1<<n)-1
while gcd(residue,M)!=1:
    residue += H
assert residue<M and all(residue % m == x for x,m in zip(local,mods))
assert all(any(canonical(x,k)!=canonical(y,k) for y,k in zip(local,fields))
           for x in classical(n))
print("dimension=2002 explicit_unit_bits=",residue.bit_length(),
      " proper_even_Gold_restrictions=3 global_classical_orbit_matches=0",sep="")
print(f"unit={residue}")
