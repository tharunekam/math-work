"""Exhaust small ordinary B3 rows and both arbitrary translated integer windows."""
from collections import Counter
from math import comb
import argparse
import itertools
import json


def b3_rows(limit, maximum):
    for size in range(2, maximum + 1):
        for row in itertools.combinations(range(limit + 1), size):
            triples = list(itertools.combinations_with_replacement(row, 3))
            if len({sum(t) for t in triples}) == len(triples):
                yield row


def verify(limit, maximum):
    cases = separated = strict_gain = doubles = anchor_cancellations = 0
    rows = 0
    double_example = gain_example = None
    for row in b3_rows(limit, maximum):
        rows += 1
        represented = {b - a: (a, b) for a, b in itertools.combinations(row, 2)}
        windows = [(row[i], row[j], row[i:j + 1]) for i in range(len(row))
                   for j in range(i, len(row))]
        differences = sorted(represented)
        for low, high, anchors in windows:
            for i, lo in enumerate(differences):
                for j in range(i, len(differences)):
                    hi = differences[j]
                    tested = differences[i:j + 1]
                    allowed = high - low + hi - lo + 1
                    occupancy = sum(low + lo <= x <= high + hi for x in row)
                    records = [(x + d, x, represented[d][0], represented[d][1])
                               for x in anchors for d in tested if x != represented[d][0]]
                    assert all(r[0] not in row and low + lo <= r[0] <= high + hi for r in records)
                    tagged = {(value, a <= b) for value, a, _, b in records}
                    assert len(records) == len(tagged)
                    proper = {r[0] for r in records}
                    sig = len(proper)
                    cancelled = [represented[d][1] for d in tested if represented[d][0] in anchors]
                    incoming = Counter(represented[d][0] for d in tested if represented[d][1] in anchors)
                    correction = sum(comb(k, 2) for k in incoming.values())
                    full = {x + d for x in anchors for d in tested}
                    assert proper == full.difference(row)
                    assert full.intersection(row) == set(cancelled)
                    assert sig + correction + len(cancelled) == len(anchors) * len(tested)
                    if (count := len(records) - sig) > 0:
                        doubles += 1
                        if double_example is None:
                            double_example = [row, [low, high], [lo, hi], count]
                    if high <= lo:
                        separated += 1
                        assert len(records) == sig
                    factor = 1 if high <= lo else 2
                    assert (len(anchors) - 1) * len(tested) <= len(records) <= factor * (allowed - occupancy)
                    if occupancy and records:
                        strict_gain += 1
                        if gain_example is None and high <= lo:
                            gain_example = [row, [low, high], [lo, hi], len(records), allowed, occupancy]
                    anchor_cancellations += len(anchors) * len(tested) - len(records)
                    cases += 1
    return dict(limit=limit, maximumSize=maximum, rows=rows, intervalPairs=cases,
                separatedPairs=separated, nonemptyDeletedSitePalettes=strict_gain,
                doubleFibresPresent=doubles, deletedAnchorIncidences=anchor_cancellations,
                firstDoubleExample=double_example, firstSeparatedGain=gain_example)


def verify_subsets(limit):
    def subsets(seq):
        return [p for k in range(len(seq) + 1) for p in itertools.combinations(seq, k)]
    rows = cases = both = 0
    two_losses = None
    for row in b3_rows(limit, 6):
        rows += 1
        endpoints = {v-u: (u, v) for u, v in itertools.combinations(row, 2)}
        for tested in subsets(sorted(endpoints)):
            for anchors in subsets(row):
                lower = [endpoints[d][0] for d in tested if endpoints[d][1] in anchors]
                upper = [endpoints[d][1] for d in tested if endpoints[d][0] in anchors]
                flip = sum(comb(k, 2) for k in Counter(lower).values())
                cancelled = len(upper) - len(set(upper))
                full = {x+d for x in anchors for d in tested}
                assert len(full) + flip + cancelled == len(anchors) * len(tested)
                assert full.intersection(row) == set(upper)
                assert len(full.difference(row)) + flip + len(upper) == len(anchors) * len(tested)
                if flip and cancelled:
                    both += 1
                    if two_losses is None:
                        two_losses = [row, anchors, tested, flip, cancelled]
                cases += 1
    return dict(limit=limit, rows=rows, arbitraryAnchorGapSubsetPairs=cases,
                simultaneousReversedAndCancelledValues=both, firstBoth=two_losses)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=22)
    parser.add_argument("--maximum", type=int, default=6)
    parser.add_argument("--all-subsets-through", type=int, default=14)
    parsed = parser.parse_args()
    result = verify(parsed.limit, parsed.maximum)
    result["arbitrarySubsets"] = verify_subsets(parsed.all_subsets_through)
    print(json.dumps(result, indent=2))
