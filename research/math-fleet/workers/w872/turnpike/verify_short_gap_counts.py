"""Count disjoint three-subset pairs at gaps one, two and three in cubic Bose sets."""

from itertools import combinations

from verify_bose_insertions import bose


def gap_counts(marks):
    triples = {
        x + y + z: (1 << i) | (1 << j) | (1 << k)
        for (i, x), (j, y), (k, z) in combinations(enumerate(marks), 3)
    }
    return tuple(
        sum(1 for total, mask in triples.items()
            if total + gap in triples and mask & triples[total + gap] == 0)
        for gap in (1, 2, 3)
    )


if __name__ == "__main__":
    for q, expected in ((19, (44, 39, 52)), (31, (228, 267, 240)),
                        (43, (915, 859, 924)), (61, (2695, 2732, 2770))):
        marks, *_ = bose(q)
        observed = gap_counts(marks)
        assert observed == expected, (q, observed)
        print(f"q={q}  P(1), P(2), P(3) = {observed}")
