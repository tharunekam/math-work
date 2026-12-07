"""Replay both exact finite certificates using only Python's standard library."""
import json
import math
from pathlib import Path

def band(n):
    target = (n + 1).bit_length() - 1
    error = math.isqrt(target) + (math.isqrt(target)**2 < target) + 4
    return max(0, target - error), target + error

def counts(members, limit):
    values = [0] * (limit+1)
    for a in members:
        for b in members:
            if a+b <= limit:
                values[a+b] += 1
    return values

def read(name):
    return json.loads(Path(__file__).with_name(name).read_text())

first = read('prefix-4095.json')['elements']
assert first == sorted(set(first)) and 0 <= first[0] and first[-1] <= 4095
r = counts(first, 4099)
assert all(band(n)[0] <= r[n] <= band(n)[1] for n in range(4099))
assert r[4099] == 24 and band(4099)[1] == 20
second = read('prefix-4607.json')['witness']
assert second == sorted(set(second)) and 0 <= second[0] and second[-1] <= 4607
r = counts(second, 9214)
assert all(band(n)[0] <= r[n] <= band(n)[1] for n in range(4608))
assert all(r[n] <= band(n)[1] for n in range(9215))
assert (r[4610], band(4610)[0], r[4680], band(4680)[1]) == (0,4,20,20)
assert [a for a in second if 4610-a > 4607] == [0,1,2]
assert {70,71} <= set(second)
print('First prefix: 232 elements, passes n=0..4098, forced count 24 exceeds 20 at 4099.')
print('Second prefix: 238 elements, passes n=0..4607, upper bound passes n=0..9214.')
print('At n=4680 the upper bound forbids adding either 4609 or 4610; at n=4610 that leaves at most 2 of the required 4 representations.')

# The larger horizons use separate witnesses from seeded finite searches.
for certificate in read('prefix-feasible.json')['witnesses']:
    horizon = certificate['horizon']
    members = certificate['elements']
    assert members == sorted(set(members)) and 0 <= members[0] <= members[-1] <= horizon
    values = counts(members, horizon)
    for n, value in enumerate(values):
        lo, hi = band(n)
        assert lo <= value <= hi, (horizon, n, value, lo, hi)
    print(f'{len(members)} elements satisfy every ordered-count constraint through {horizon}.')

    certified = certificate['global_upper_prefix']
    cutoff = certified['cutoff']
    prefix = [a for a in members if a <= cutoff]
    assert len(prefix) == certified['member_count']
    all_old = counts(prefix, 2*cutoff)
    assert all(old <= band(n)[1] for n, old in enumerate(all_old))
    next_member = next(a for a in members if a > cutoff)
    assert next_member == certified['next_member']
    n = certified['overflow_sum']
    new_count = counts(prefix + [next_member], n)[n]
    assert new_count == certified['overflow_count'] > band(n)[1] == certified['bound']
    print(f'The prefix through {cutoff} obeys every future upper cap; including {next_member} forces {new_count} at {n}.')

last = read('prefix-feasible.json')['witnesses'][-1]
assert last['horizon'] == 9864 and 9859 in last['elements']
prior = [a for a in last['elements'] if a <= 9858]
raw = counts(prior, 9865)
assert raw[9859] == 4 and band(9859)[0] == 5
assert raw[9865] == 22 and band(9865)[1] == 21
print('This prefix at 9858 extends through 9864 by adding 9859 alone. Its old count 22 at 9865 precludes every extension through 9865.')
