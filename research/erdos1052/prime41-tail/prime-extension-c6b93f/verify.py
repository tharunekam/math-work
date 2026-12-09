import json
from math import isqrt
from pathlib import Path

K = {3,5,7,13,127,163,1303,3301,3361,8191}
prior = {2003,2113,2131,2161,2179}
rows = json.loads(Path(__file__).with_name('rows.json').read_text())

def prime(n):
    return n >= 2 and (n == 2 or n % 2 != 0 and all(n % k for k in range(3,isqrt(n)+1,2)))

seen = set()
for d, chain, collision in rows:
    assert 1913 <= d < 3000 and d % 8 in (1,3) and prime(d)
    assert d not in seen | prior
    seen.add(d)
    assert chain and len(chain) == len(set(chain))
    assert all(prime(q) and q not in K | {2,41} for q in chain)
    q = chain[0]
    assert (4**d+1) % q == 0 and pow(4,d,q) == q-1
    assert all((x+1)%y == 0 for x,y in zip(chain,chain[1:]))
    if collision is None:
        assert chain[-1] <= 18128
    else:
        t,s = collision
        assert (t,s) in {(3,5),(7,13)} and chain[-1] != s
        assert t in K and s in K
        assert (chain[-1]+1)%t == (s+1)%t == 0
        assert ((chain[-1]+1)*(s+1)) % (t*t) == 0
assert (1591150987961+1)%9 == 0
eligible = {d for d in range(1913,3000) if d%8 in (1,3) and prime(d)}
assert prior <= eligible
remaining = sorted(eligible - seen - prior)
assert remaining == [1979,2129,2267,2657,2659,2897,2971]
print('new rows:',len(seen))
print('eligible indices [1913,3000):',len(eligible))
print('previously excluded in interval:',len(prior))
print('remaining:',remaining)
print('minimum prime divisor >= 1979; binary exponent >= 3958, under inherited hypotheses')
