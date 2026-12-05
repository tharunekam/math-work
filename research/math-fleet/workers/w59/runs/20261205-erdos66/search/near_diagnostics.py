"""Recompute ordered row violations, e.g. python near_diagnostics.py experiments/doubling-candidate-8192.json."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

import search


def diagnose(path):
    data = json.loads(path.read_bytes())
    if data.get('status') != 'OPTIMIZATION_CANDIDATE' or data.get('target') != search.TARGET:
        raise ValueError('Expected optimization candidate data')
    points, horizon = data['elements'], data['horizon']
    if points != sorted(set(points)) or any(type(a) is not int or not 0 <= a < horizon for a in points):
        raise ValueError('Invalid list of elements')
    counts = [0] * horizon
    for i, a in enumerate(points):
        for b in points[i:]:
            if a + b >= horizon:
                break
            counts[a + b] += 1 if a == b else 2
    rows = []
    by_range = {}
    for n in range(64, horizon):
        start = (n // 512) * 512
        key = f'{max(64, start)}..{min(start + 511, horizon - 1)}'
        by_range.setdefault(key, [0, 0])
        lo, hi = search.interval(n)
        miss = max(0, lo - counts[n], counts[n] - hi)
        if miss:
            rows.append((n, miss, counts[n] < lo))
            by_range[key][0] += 1
            by_range[key][1] += miss
    histogram = Counter(miss for n, miss, below in rows)
    return {'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'status': data['status'], 'horizon': horizon, 'elements': len(points),
            'checked_inclusive': [64, horizon - 1], 'failing_rows': len(rows),
            'below': sum(below for n, miss, below in rows), 'above': sum(not below for n, miss, below in rows),
            'sum_band_distance': sum(miss for n, miss, below in rows),
            'maximum_band_distance': max(histogram, default=0),
            'worst_rows': [n for n, miss, below in rows if miss == max(histogram)],
            'first_failure': rows[0][0] if rows else None, 'last_failure': rows[-1][0] if rows else None,
            'distance_histogram': dict(sorted(histogram.items())),
            'range_values_are': ['failing_rows', 'sum_band_distance'], 'by_range': by_range}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    print(json.dumps(diagnose(args.candidate), separators=(',', ':')))
