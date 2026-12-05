"""Rebuild the geometric input clause set and replay the W132 H4 resolution trace."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


def rows(source, family):
    pattern = rf"^def {family}(\d+) : Array Nat := #\[([^\]]*)\]$"
    groups = {int(index): values.split(",") for index, values in re.findall(pattern, source, re.M)}
    return [int(word, 0) for index in range(len(groups)) for word in groups[index]]


def unpack(word, width, limit):
    values = []
    while word > 1:
        if len(values) >= limit:
            raise ValueError("overlong packed entry")
        values.append(word % (1 << width))
        word >>= width
    return values


def orientation(a, b, c, bit):
    return 2 * (256*a + 16*b + c) + bit


def endpoint(tag, a, b, bit):
    return 2 * (4096 + 256*tag + 16*a + b) + bit


# Generate the admissible clauses forward from ordered sets of points.
# This avoids reconstructing a rule by matching a certificate clause.
def geometric_clauses():
    result = {}
    points = range(16)
    for (a, b, c), bit in [((6, 7, 8), 1), ((7, 8, 9), 0), ((6, 7, 9), 0),
                           ((6, 8, 9), 0), ((4, 5, 6), 0), ((3, 4, 5), 0),
                           ((7, 9, 10), 0)]:
        result[(orientation(a, b, c, bit),)] = "prescribed sign"
    for a, b in combinations(points, 2):
        result[(endpoint(3, a, b, 0), endpoint(2, a, b, 0))] = "joined four and four"
        result[(endpoint(1, a, b, 0), endpoint(4, a, b, 0))] = "joined three and five"
    for a, b, c in combinations(points, 3):
        result[(orientation(a, b, c, 0), endpoint(1, a, c, 1))] = "positive three"
    for group in combinations(points, 4):
        a, b, c, d = group
        for bit, tag in [(0, 3), (1, 2)]:
            result[(orientation(a, b, c, bit), orientation(b, c, d, bit),
                    endpoint(tag, a, d, 1))] = "four with common endpoints"
        for first, middle, last in combinations(combinations(group, 3), 3):
            for bit in (0, 1):
                result[(orientation(*first, bit), orientation(*middle, 1-bit),
                        orientation(*last, bit))] = "packet monotonicity"
    for a, b, c, d, e in combinations(points, 5):
        for bit in (0, 1):
            chain = (orientation(a, b, c, bit), orientation(b, c, d, bit),
                     orientation(c, d, e, bit))
            if bit:
                result[chain + (endpoint(4, a, e, 1),)] = "negative five"
            else:
                result[chain] = "forbidden positive five"
    for group in combinations(points, 6):
        result[tuple(orientation(*group[i:i+3], 1) for i in range(4))] = "forbidden negative six"
    return result


def replay(source):
    raw = source.read_bytes()
    lean = raw.decode()
    clauses = [unpack(word, 11, 32) for word in rows(lean, "lit")]
    reasons = [unpack(word, 14, 75) for word in rows(lean, "reason")]
    dictionary = rows(lean, "pair")
    physical = list(map(int, re.search(r"def physical : Array Nat := #\[([^\]]+)\]", lean)[1].split(",")))
    first = 5112
    if len(reasons) != 3801 or len(clauses) != first + len(reasons) or clauses[-1]:
        raise ValueError("unexpected trace bounds or terminal clause")
    allowed = geometric_clauses()
    sources = Counter()
    for i, clause in enumerate(clauses[:first]):
        physical_clause = tuple(2*physical[literal//2] + literal%2 for literal in clause)
        if physical_clause not in allowed:
            raise ValueError(f"geometrically unsupported input clause {i}")
        sources[allowed[physical_clause]] += 1

    @lru_cache(maxsize=None)
    def expand(label, depth=7):
        if label < 8912 or depth == 0:
            return (label,)
        slot = label - 8912
        packed_pair = dictionary[slot//16] >> (28*(slot%16))
        return expand(packed_pair % 16384, depth-1) + expand((packed_pair >> 14) % 16384, depth-1)

    used = 0
    parents = {}
    max_used = 0
    for i, compressed in enumerate(reasons, first):
        false_literals = set(clauses[i])
        length = 0
        parents[i] = []
        for index in (j for token in compressed for j in expand(token)):
            if index >= i:
                raise ValueError(f"non-earlier reason {index} at {i}")
            undecided = [v for v in clauses[index] if v not in false_literals]
            length += 1
            parents[i].append(index)
            if not undecided:
                break
            if len(undecided) > 1:
                raise ValueError(f"non-unit inference at row {i}, reason {index}")
            false_literals.add(undecided[0] ^ 1)
        else:
            raise ValueError(f"no contradiction at row {i}")
        used += length
        max_used = max(max_used, length)
    reachable = {len(clauses)-1}
    for index in reversed(range(first, len(clauses))):
        if index in reachable:
            reachable.update(parents[index])
    unit_rows = []
    for index in sorted(reachable.intersection(range(first))):
        if len(clauses[index]) != 1:
            continue
        literal = clauses[index][0]
        point_code = physical[literal//2]
        unit_rows.append({"index": index, "triple": [point_code//256, point_code//16%16, point_code%16],
                          "positive": bool(literal%2)})
    return dict(reachable_source_rows=sum(i<first for i in reachable),
                reachable_deductions=sum(i>=first for i in reachable), reachable_unit_rows=unit_rows,
                sha256=sha256(raw).hexdigest(), input_clauses=first,
                geometric_rules_used=dict(sorted(sources.items())), rup_deductions=len(reasons),
                hint_steps_used=used, maximum_hints_used_in_one_deduction=max_used,
                terminal_clause=clauses[-1], terminal_index=len(clauses)-1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path)
    print(json.dumps(replay(parser.parse_args().proof), indent=2))
