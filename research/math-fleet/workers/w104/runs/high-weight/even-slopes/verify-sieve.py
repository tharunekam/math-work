"""Independent multiplicative-circle, special-output and mass replay in actual fields."""
import csv
import math
import runpy
from collections import Counter, defaultdict
from pathlib import Path

folder = Path(__file__).resolve().parent
Field = runpy.run_path(str(folder / 'verify-even.py'))['Field']
rows = defaultdict(dict)
models = {}
for line in csv.DictReader((folder / 'output-one-residues.csv').open()):
    m, modulus, eta, generator, residue, i = map(int, line.values())
    assert residue not in rows[m]
    rows[m][residue] = i
    assert models.setdefault(m, (modulus, eta, generator)) == (modulus, eta, generator)

for m, expected in [(2, 2), (4, 2), (8, 18), (16, 1990)]:
    modulus, eta, generator = models[m]
    K = Field(m, modulus, eta)
    q, order = K.q, K.q + 1
    assert all(order % d for d in range(2, math.isqrt(order) + 1))
    assert generator != 1 and K.power(generator, order) == 1
    hs = {}
    z = 1
    for i in range(1, q // 2 + 1):
        z = K.prod(z, generator)
        h = z // q
        assert h and h not in hs
        hs[h] = i
    inverse = [0] * q
    # Batch inversion by prefix products, independent of the search implementation.
    xs = list(hs)
    prefix = [1]
    for h in xs:
        prefix.append(K.mul(prefix[-1], h))
    v = K.power(prefix[-1], q - 2)
    for i in reversed(range(len(xs))):
        h = xs[i]
        inverse[h] = K.mul(v, prefix[i]); v = K.mul(v, h)
        assert K.mul(h, inverse[h]) == 1
    predicted = set()
    for h,i in hs.items():
        if inverse[h] in hs:
            j = hs[inverse[h]]
            r = j * pow(i, -1, order) % order
            predicted.update([r, order-r])
    assert predicted == set(rows[m]) and len(predicted) == expected
    for r,i in rows[m].items():
        u = K.power(generator,i)
        x = K.power(1^u,q*q-2)
        d = q-2+(q-1)*((r-(q-2))*pow(q-1,-1,order)%order)
        assert d%(q-1)==q-2 and d%order==r and x//q==1
        assert K.power(x,d)^K.power(x^1,d)==1
    print(f'GF(2^{2*m}): exact {expected} output-one residue classes; every displayed trace-one input checked directly')

for m in [2,4]:
    modulus, eta, _ = models[m]
    K = Field(m,modulus,eta);q=K.q
    checked=0
    for d in range(1,q*q-1):
        if math.gcd(d,q*q-1)!=1:continue
        powers=[K.power(x,d) for x in range(q*q)]
        derivatives=[powers[x]^powers[x^1] for x in range(q*q)]
        bins=Counter(derivatives[q:q*2:2]); measured=sum(b<q for b in derivatives)
        assert measured==2*q+4*sum(n*(n-1) for n in bins.values())
        for j in range(m):
            if d%(q+1) in (2**j,(q+1)-2**j):
                k=math.gcd(2**j-d,q-1)
                assert measured==(k+1)*q
                if d%(q-1)==q-2:
                    counts=Counter(b for b in derivatives if b<q)
                    assert (max(counts.values())>4)==(m//math.gcd(m,j)%2==0)
        checked+=1
    print(f'GF(2^{2*m}): exact real-output mass checked by exhaustive derivatives on all {checked} permutation exponents')
