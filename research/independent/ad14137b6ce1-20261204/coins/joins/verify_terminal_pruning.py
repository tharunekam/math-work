from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def naive_radius(width):
    maximum = 1 << width
    frontiers = [set() for _ in range(maximum + 1)]
    frontiers[0].add((0, 0))
    frontiers[1].add((1, 0))
    for value in range(2, maximum + 1):
        half = value // 2
        if value % 2 == 0:
            frontiers[value] = frontiers[half]
        else:
            candidates = {(p + 1, n) for p, n in frontiers[half]}
            candidates.update((p, n + 1) for p, n in frontiers[half + 1])
            frontiers[value] = {x for x in candidates if not any(
                y != x and y[0] <= x[0] and y[1] <= x[1] for y in candidates)}
    radii = [min(max(p, n) for p, n in f) for f in frontiers[:maximum]]
    return [max(radii[:1 << t]) for t in range(width + 1)]

def main():
    analytic = [t // 4 + 2 for t in range(128)]
    analytic[:3] = [0, 1, 1]
    fallback = analytic.copy()
    by_budget = {}
    for b in range(2,15):
        source = f'exact-bad-budget-{b}.json' if b < 6 else f'packed-bad-budget-{b}.json'
        doc = json.loads((HERE / source).read_text())
        rows = {row['width']: int(row['bad']) for row in doc['rows']}
        by_budget[b] = rows
        for t, bad in rows.items():
            if t <= 127 and bad == 0:
                analytic[t] = min(analytic[t], b)
    table = list(map(int, (HERE / 'terminal-radius.txt').read_text().split()))
    assert table[:128] == analytic and all(t >= 0 for t in table)
    assert table[:17] == naive_radius(16)
    receipts = []
    source_hash = digest(HERE / 'terminal_bad_words.cpp')
    for path in sorted(HERE.glob('pruned-b*-w*.json')):
        doc = json.loads(path.read_text())
        assert doc['source_sha256'] == source_hash
        b, w = doc['budget'], doc['width']
        lo, hi = int(doc['bad_lower']), int(doc['bad_upper'])
        assert 0 <= lo <= hi <= 1 << w
        layers = doc['layers']
        assert len(layers) == doc['depth_completed']
        assert all(0 <= states <= doc['state_cap'] for states, _ in layers)
        upper = [1 << w] + [int(value) for _, value in layers]
        assert upper == sorted(upper, reverse=True)
        assert upper[-1] == hi
        is_exact = doc['status'] == 'complete'
        if is_exact:
            assert layers[-1][0] == 0 and lo == hi
        if b in by_budget:
            assert lo <= by_budget[b][w] <= hi
        receipts.append(dict(budget=b, width=w, exact=is_exact, bad_lower=str(lo),
                             bad_upper=str(hi), peak_states=max(d for d, _ in layers),
                             source=path.name, receipt_sha256=digest(path)))
    receipts.sort(key=lambda d:(d['budget'], d['width']))
    result = dict(scope='finite unrestricted signed-word counts only',
                  source_sha256=source_hash, radius_sha256=digest(HERE/'terminal-radius.txt'),
                  radius_match_to_direct_pareto_through=16,
                  radii_stronger_than_analytic=sum(x < y for x,y in zip(table,fallback)),
                  matched_unpruned_rows=sum(r['budget'] in by_budget for r in receipts), rows=receipts)
    (HERE/'terminal-pruning-receipt.json').write_text(json.dumps(result, indent=2)+'\n')
    print(f"{sum(r['exact'] for r in receipts)} exact rows and {sum(not r['exact'] for r in receipts)} bounded rows")

if __name__ == '__main__':
    main()
