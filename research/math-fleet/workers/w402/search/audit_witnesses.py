"""Compute the complete simple-cycle spectrum of the proposed shorter-cycle witnesses."""
from collections import Counter
import json
from pathlib import Path


def spectrum(masks):
    n = len(masks)
    assert all(mask.bit_length() <= n and not ((mask >> v) & 1) for v, mask in enumerate(masks))
    assert all((masks[u] >> v) & 1 == (masks[v] >> u) & 1 for u in range(n) for v in range(n))
    counts = Counter()
    sixteen = None
    for root in range(n):
        def visit(path, used):
            nonlocal sixteen
            v = path[-1]
            if len(path) >= 3 and masks[v] & (1 << root) and path[1] < v:
                counts[len(path)] += 1
                if len(path) == 16 and sixteen is None:
                    sixteen = list(path)
            for w in range(root + 1, n):
                if masks[v] & (1 << w) and not used & (1 << w):
                    visit(path + [w], used | (1 << w))
        visit([root], 1 << root)
    return dict(sorted(counts.items())), sixteen


def main():
    folder = Path(__file__).parent
    results = []
    for line in (folder / 'squares-octagons.ndjson').read_text().splitlines():
        row = json.loads(line)
        if row['status'] != 'counterexample':
            continue
        masks = row['adjacency']
        counts, witness = spectrum(masks)
        degrees = [m.bit_count() for m in masks]
        assert min(degrees) >= 2 and degrees.count(2) <= 2
        assert not counts.get(4) and not counts.get(8) and counts.get(16)
        results.append({'vertices': len(masks), 'degrees': degrees, 'cycle_counts': counts,
                        'sixteen_cycle': witness, 'adjacency': masks})
    print(json.dumps(results, indent=2))


if __name__ == '__main__':
    main()
