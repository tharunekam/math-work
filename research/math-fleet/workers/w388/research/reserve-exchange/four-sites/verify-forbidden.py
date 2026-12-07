"""Check the excluded support profiles using only 39 explicit nine-edge boards."""
from itertools import combinations, product
from pathlib import Path
import json

def guaranteed(rows, columns):
    return (columns == 9 and rows >= 5) or (rows == 9 and columns >= 5) or min(rows, columns) >= 8


def check(case):
    colors = [[tuple(edge) for edge in color] for color in case["colors"]]
    assert len(colors) == 3
    for color in colors:
        assert len(color) == len({x for x, _ in color}) == len({y for _, y in color}) == 3
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(colors, 2))
    endpoints = [edge for color in colors for edge in color]
    profile = (len({x for x, _ in endpoints}), len({y for _, y in endpoints}))
    assert profile == (case["r"], case["c"])
    u, v = case["deleted"]
    rainbows = [choices for choices in product(*colors)
                if len({x for x, _ in choices}) == len({y for _, y in choices}) == 3]
    assert len(rainbows) == case["rainbowsBeforeDeletion"] > 0
    assert all(any(x == u or y == v for x, y in triple) for triple in rainbows)
    return profile


def main():
    cases = json.loads(Path(__file__).with_name("forbidden-pairs.json").read_text())
    expected = {(r, c) for r in range(3, 10) for c in range(3, 10) if not guaranteed(r, c)}
    seen = {check(case) for case in cases}
    assert len(cases) == len(seen) == len(expected) == 39 and seen == expected
    print("39 exact negative profiles, 1053 choices checked, 10 complementary positive profiles")


if __name__ == "__main__":
    main()
