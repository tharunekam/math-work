"""Reconstruct the reachable states by text splitting, then check arithmetic splits."""
import hashlib
import json
from collections import Counter, deque
from pathlib import Path


def digits_most_significant_first(n, base):
    digits = []
    while n:
        n, last = divmod(n, base)
        digits.append(str(last))
    return "".join(reversed(digits))


def maximal_blocks(base, source):
    square = digits_most_significant_first(source * source, base)
    return [int(run, base) for run in square.split("0") if run]


def lean_successors(base, source):
    digits = []
    number = source**2
    while number:
        number, digit = divmod(number, base)
        digits.append(digit)

    targets = []
    for start in range(len(digits)):
        if start and digits[start - 1] != 0:
            continue
        value, place = 0, 1
        for digit in digits[start:]:
            if digit == 0:
                break
            value += place * digit
            place *= base
        targets.append(value)
    return targets


def verify(base):
    # BFS discovers only reachable states. Each predecessor gives an actual edge.
    todo = deque([2])
    previous, distance = {2: None}, {2: 0}
    while todo:
        x = todo.popleft()
        for y in maximal_blocks(base, x):
            if y not in previous:
                previous[y] = x
                distance[y] = distance[x] + 1
                todo.append(y)

    universe = frozenset(previous)
    assert 0 not in universe
    edges = 0
    occurrences = 0
    extra_zeros = 0
    zero_example = None
    for x in sorted(universe):
        actual = maximal_blocks(base, x)
        verifier = lean_successors(base, x)
        # Reversing the digits reverses the order of runs but preserves their
        # interpreted values. Empty runs are the upstream verifier's extra zeros.
        assert actual == [y for y in reversed(verifier) if y]
        assert set(actual) <= universe
        zeros = verifier.count(0)
        if zeros and zero_example is None:
            zero_example = {"state": x, "square_digits": digits_most_significant_first(x * x, base),
                            "actual": actual, "upstream_verifier": verifier}
        extra_zeros += zeros
        edges += len(set(actual))
        occurrences += len(actual)
    assert lean_successors(base, 0) == []
    greatest = max(universe)
    max_path = []
    x = greatest
    while x is not None:
        max_path.append(x)
        x = previous[x]
    max_path.reverse()
    assert max_path[0] == 2
    assert all(y in lean_successors(base, x) for x, y in zip(max_path, max_path[1:]))
    canonical_states = "".join(f"{x}\n" for x in sorted(universe)).encode("ascii")
    return {
        "base": base, "nonzero_states": len(universe), "greatest": str(greatest),
        "distinct_edges": edges, "nonempty_block_occurrences": occurrences,
        "extra_zero_occurrences_in_upstream_successors": extra_zeros,
        "example_extra_zero": zero_example, "max_shortest_distance": max(distance.values()),
        "distance_histogram": dict(sorted(Counter(distance.values()).items())),
        "path_to_greatest": [str(x) for x in max_path],
        "canonical_states_format": "increasing decimal values, one per line, final LF",
        "canonical_states_sha256": hashlib.sha256(canonical_states).hexdigest(),
    }


def bfile_row(path, row):
    return next(int(line.split()[1]) for line in path.read_text().splitlines()
                if line.split() and line.split()[0] == str(row))


if __name__ == "__main__":
    sources = Path(__file__).resolve().parents[2] / "a242802/resume-1314/scout-followup"
    results = [verify(b) for b in (2, 3, 4, 5, 6, 8)]
    for result in results:
        base = result["base"]
        assert result["nonzero_states"] == bfile_row(sources / "113918-bfile.txt", base)
        assert int(result["greatest"]) == bfile_row(sources / "113917-bfile.txt", base)
    print(json.dumps(results, indent=2))
