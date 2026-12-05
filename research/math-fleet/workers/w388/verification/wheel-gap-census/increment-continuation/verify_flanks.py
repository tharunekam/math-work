"""Verify every two-flank capacity for up to five newly available primes."""
from collections import Counter
from math import gcd, prod
from pathlib import Path
import json


def phase_table(m):
    k = m + 1
    Q = prod(p for p in [2, 3, 5, 7, 11, 13] if p <= 2*k)
    units = [j for j in range(Q) if gcd(j, Q) == 1]
    count = len(units)

    def unit(j):
        block, index = divmod(j, count)
        return block*Q + units[index]

    left = [[unit(i) - unit(i-j) for j in range(k)] for i in range(count)]
    right = [[unit(i+j) - unit(i) for j in range(k)] for i in range(count)]
    best = [None] * (Q // 2)
    witnesses = [None] * (Q // 2)
    for i, origin in enumerate(units):
        for j, end in enumerate(units):
            phase = (end-origin) % Q
            assert phase % 2 == 0
            gain = max(l+r for l, r in zip(left[i], reversed(right[j])))
            cell = phase // 2
            if best[cell] is None or gain < best[cell]:
                best[cell] = gain
                witnesses[cell] = [origin, end]
    assert None not in best
    return dict(k=k, Q=Q, totient=count,
                histogram={str(key): val for key, val in Counter(best).items()},
                capacities=best, witnesses=witnesses)


def direct_splits():
    """Recheck the precise finite condition fed to the canonical Lean proof."""
    triples = []
    for a5 in [1, 3, 4]:
        for a7 in [1, 3, 4, 5, 6]:
            phase = [(2, 1), (3, 1), (5, a5), (7, a7)]
            choices = []
            for t in range(17):
                missing = []
                for j in range(1, 17):
                    old_coordinate = j if j <= t else 1+j
                    if all((old_coordinate-r-t) % p for p, r in phase):
                        missing.append(j)
                if len(missing) <= 3:
                    choices.append((t, missing))
            assert choices
            triples.append([a5, a7, *choices[0]])
    return triples


def main():
    expected = json.loads(Path(__file__).with_name("phase-table.json").read_text())
    actual = {str(m): phase_table(m) for m in range(1, 6)}
    assert actual == expected
    assert actual["3"]["capacities"][1] == 16
    splits = direct_splits()
    assert splits == json.loads(Path(__file__).with_name("phase-two-splits.json").read_text())
    print(json.dumps({"phase_histograms": {m: v["histogram"] for m, v in actual.items()},
                      "verified_lean_splits": splits}, sort_keys=True))


if __name__ == "__main__":
    main()
