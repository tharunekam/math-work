"""Verify an odd affine-independent seven-set and an ordinary dependence on each deletion."""
from itertools import combinations
import json


def sums(values):
    result = [0]
    for value in values:
        result.extend([s + value for s in result])
    return result


def main():
    points = (1, 3, 5, 9, 15, 27, 49)
    levels = [
        len({sum(t) for t in combinations(points, k)})
        for k in range(8)
    ]
    assert levels == [1, 7, 21, 35, 35, 21, 7, 1]
    relations = [
        ([1, 3, 5], [9]),
        ([1, 5, 9], [15]),
        ([3, 9, 15], [27]),
        ([1, 49], [3, 5, 15, 27]),
    ]
    for left, right in relations:
        assert not set(left) & set(right) and sum(left) == sum(right)
    deletion_witnesses = {}
    for a in points:
        witnesses = [i for i, (left, right) in enumerate(relations)
                     if a not in set(left + right)]
        assert witnesses
        deletion_witnesses[a] = witnesses[0]
    independent = next(t for t in combinations(points, 5) if len(set(sums(t))) == 32)
    print(json.dumps(dict(points=points, distinct_sums_by_cardinality=levels,
                          ordinary_dimension=5, independent_five=independent,
                          relations=relations, deletion_witnesses=deletion_witnesses), indent=2))


if __name__ == "__main__":
    main()
