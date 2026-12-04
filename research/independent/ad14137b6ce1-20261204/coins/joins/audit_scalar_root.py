"""Root review: independent integer scalar histograms and recorded event cover.

The high-width check uses Python arbitrary-precision counts, including a
deliberately low cost cap. The small-width check computes F(n) separately
for every integer, without the distribution-state transition.
"""
from collections import Counter, defaultdict
from pathlib import Path
from fractions import Fraction
import hashlib, json, subprocess, tempfile

HERE = Path(__file__).resolve().parent


def by_integer(width, a, d, cap):
    costs = [0, a]
    for n in range(2, 1 << width):
        k = n // 2
        costs.append(costs[k] if n % 2 == 0 else
                     min(costs[k] + a, costs[k + 1] + d - a))
    return Counter(min(cap, x) for x in costs)


def by_states(width, a, d, cap):
    # States are the two neighbor costs modulo a common offset. Keeping
    # their difference separately avoids any loss from clipping the offset.
    states = {(0, a): 1}
    for _ in range(width):
        out = defaultdict(int)
        for (cost, delta), multiplicity in states.items():
            middle = min(a, delta + d - a)
            out[cost, middle] += multiplicity
            out[min(cap, cost + middle), delta - middle] += multiplicity
        states = out
    counts = Counter()
    for (cost, _), multiplicity in states.items():
        counts[cost] += multiplicity
    assert sum(counts.values()) == 1 << width
    return counts


def main():
    exe = Path('/tmp/coin_scalar_dist_ad14137')
    assert exe.exists()
    cases = [(1, 2, 13, 100), (2, 5, 13, 100),
             (47, 95, 13, 1000), (48, 95, 13, 1000),
             (1, 2, 127, 12), (47, 95, 127, 570),
             (48, 95, 127, 570), (47, 95, 412, 285)]
    checked = []
    with tempfile.TemporaryDirectory(prefix='scalar-root-audit-') as tmp:
        root = Path(tmp)
        for a, d, width, cap in cases:
            (root / 'widths').write_text(str(width))
            subprocess.run([str(exe), str(a), str(d), str(cap),
                            str(root / 'widths'), str(root / 'out')], check=True)
            observed = Counter()
            for line in (root / 'out').read_text().splitlines():
                w, cost, words = line.split()
                assert int(w) == width
                observed[int(cost)] = int(words, 16)
            expected = (by_integer(width, a, d, cap) if width <= 13 else
                        by_states(width, a, d, cap))
            assert observed == expected, (a, d, width, cap)
            checked.append({'a': a, 'd': d, 'width': width, 'cap': cap,
                            'mass': str(sum(observed.values()))})

    # Check the logical interval implications directly at each recorded end.
    source = HERE / 'scalar-tail-refined.json'
    rows = json.loads(source.read_text())['rows']
    events = 0
    for row in rows:
        width, m = row['width'], row['budget']
        covered = Fraction(m, width)
        stop = 1 - Fraction(m - 1, width - 1)
        total = 0
        for detector in row['price_cover']:
            a, d, k = (detector[x] for x in ('a', 'd', 'scaled_cost_at_least'))
            left, right = map(Fraction, detector['covers'])
            assert left <= covered and right >= left
            phi = Fraction(a, d)
            if phi <= right:
                assert a * m / right > k - 1
            if left <= phi:
                assert d + (m - 1) * (d - a) / (1 - left) > k - 1
            covered = max(covered, right)
            total += int(detector['event_words'])
            events += 1
        assert covered >= stop
        assert int(row['bad_upper']) == min(total, 1 << width)
    report = {'scope': 'independent root audit of scalar count arithmetic and interval-cover logic',
              'root_solved': False, 'histogram_cases': checked,
              'cover_rows': len(rows), 'detector_endpoints_checked': events,
              'input_sha256': {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                  for name in ('scalar_price_distribution.cpp', 'scalar_tail_cover.py',
                               'scalar-tail-refined.json', 'audit_scalar_root.py')}}
    (HERE / 'scalar-root-audit.json').write_text(json.dumps(report, indent=2) + '\n')
    print(len(cases), 'histograms;', len(rows), 'covers;', events, 'detectors verified')


if __name__ == '__main__':
    main()
