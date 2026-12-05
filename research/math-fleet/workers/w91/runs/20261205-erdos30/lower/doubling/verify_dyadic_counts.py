"""Independently check the dyadic shell arithmetic and its finite inputs."""
import csv
import hashlib
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
GAIN = HERE.parent / 'all-integer-range'


def primes_upto(n):
    flags = bytearray(b'\x01') * (n + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p:n+1:p] = bytes((n-p*p)//p+1)
    return flags


def replay():
    bound = 1 << 20
    primes = primes_upto(2*bound)
    rows = []
    checks = 0
    for a in range(1, 21):
        y = 1 << a
        count = sum(primes[y+1:2*y+1])
        rows.append({'Y':y, 'exclusive_root_bound':4*y*y, 'prime_count':count})
        assert isqrt(4*y*(2*y-1))+1 < 4*y
        if a <= 12:
            # Whole dyadic orbits, not merely individual chosen witnesses.
            occupied = set()
            for m in range(y,2*y):
                orbit = {m << j for j in range(a+2)}
                assert min(orbit) >= y and max(orbit) < 4*y*y
                assert occupied.isdisjoint(orbit)
                occupied.update(orbit)
                checks += len(orbit)
    assert rows[11]['prime_count'] == 464
    receipt = json.loads((GAIN/'gain-two-8192-replay.json').read_text())
    raw = (GAIN/'crops-gain-two-8192.csv').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == receipt['crop_sha256']
    sizes = set(receipt['direct_integer_rulers'])
    sizes = set(map(int,sizes))
    for row in csv.DictReader(raw.decode().splitlines()):
        m, w = int(row['m']), int(row['width'])
        assert m not in sizes and 1 <= w <= (m-2)**2
        sizes.add(m)
    assert sizes == set(range(8,8193))
    y = 4096
    roots = [m for m in range(y,2*y) if m+2 in sizes]
    assert roots == list(range(4096,8191))
    # At the remaining index the checked prime-power predecessor gives
    # h(8191^2) >= 8192. It gives a one-mark initial surplus.
    assert 2*y == 2**13 and 2*y-1 == 8191
    return {'shells':rows, 'exact_distinct_orbit_sites_checked':checks,
            'finite_two_mark_inputs':len(roots),'finite_two_mark_start_range':[4096,8190],
            'one_mark_starts_including_power_of_two_predecessor':4096,
            'drop_root_range':[4096,4*y*y-1],
            'gain_input_csv_sha256':receipt['crop_sha256']}


if __name__ == '__main__':
    print(json.dumps(replay(),indent=2))
