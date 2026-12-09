"""Verify the two signed variable-width moves on every supplied W07 seed."""
import json
from math import isqrt
from pathlib import Path


def difference(m):
    s = str(m)
    return int(''.join(str(abs(ord(a) - ord(b))) for a, b in zip(s, s[1:])) or '0')


def square_root(n):
    y = isqrt(n)
    return y if y*y == n else None


def run(seeds):
    eligible = sorted(m for m in seeds if len(str(m)) % 2)
    hits = []
    for m in seeds:
        assert square_root(8*m + 1) is not None
        assert square_root(8*difference(m) + 1) is not None
    for m in eligible:
        w = len(str(m))
        q, t = 10**w, 10**((w-1)//2)
        x, d = isqrt(8*m + 1), difference(m)
        for sign in [-1, 1]:
            new_x = (2*q*q + 4*q)//3 + sign*x
            new_m = (new_x*new_x-1)//8
            new_d = difference(new_m)
            assert new_m % q == m
            assert (new_d-d) % (t*t) == 0
            new_y = square_root(8*new_d + 1)
            if new_y is not None:
                hits.append(dict(m=m, sign=sign, new_m=new_m, new_d=new_d, new_y=new_y))
    return dict(verified_source_count=len(seeds), odd_width_source_count=len(eligible),
                tested_signed_moves=2*len(eligible), exact_hits=hits,
                every_hit_target_in_eligible_sources=all(h['new_m'] in eligible for h in hits))


if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    pinned = here / 'pinned-w07-seeds'
    seeds = {int(row) for p in pinned.glob('*.txt') for row in p.read_text().splitlines() if row.strip()}
    archive = here.parent
    locally_verified = {row['finish'] for row in json.loads((archive/'pell/coupled-lifts-result.json').read_text())['hits']}
    locally_verified.update(row[4] for row in json.loads((archive/'construction/crossed_extensions.json').read_text())['triangular_outputs'])
    values = {'pinned_w07': run(seeds), 'pinned_w07_plus_local_transfer_outputs': run(seeds | locally_verified),
              'full_root_solved': False}
    (here / 'repdigit-lift-results.json').write_text(json.dumps(values, indent=2)+'\n')
    print(json.dumps(values))
