"""Enumerate all four-progression-free 23- and 24-point subsets of [0,45) by parity."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path


def dense_sides(width):
    side = defaultdict(list)
    end = 1 << width
    for m in range(end):
        k = m.bit_count()
        # The opposite side has length at most 23. Its independent
        # unrestricted maximum is computed below, before the join runs.
        if k < 9:
            continue
        if not any(m & (m >> d) & (m >> (2*d)) & (m >> (3*d)) for d in range(1, (width-1)//3+1)):
            side[k].append(m)
    return side


def mixed_rows(fixed_parity):
    rows = defaultdict(set)
    for d in range(1, 15, 2):
        for a in range(45-3*d):
            points = [a + j*d for j in range(4)]
            fixed = [v//2 for v in points if v%2 == fixed_parity]
            moving = [v//2 for v in points if v%2 != fixed_parity]
            rows[sum(1 << i for i in fixed)].add(tuple(moving))
    return rows


def columns(width, candidates):
    data = [bytearray((len(candidates)+7)//8) for _ in range(width)]
    for index, mask in enumerate(candidates):
        byte, pos = divmod(index, 8)
        while mask:
            b = mask & -mask
            data[b.bit_length()-1][byte] |= 1 << pos
            mask ^= b
    return [int.from_bytes(raw, "little") for raw in data]


def interleave(mask, parity):
    result = 0
    while mask:
        low = mask & -mask
        result |= 1 << (2*(low.bit_length()-1) + parity)
        mask ^= low
    return result


def run():
    catalogues = [dense_sides(23), dense_sides(22)]
    maxima = [max(side) for side in catalogues]
    assert max(maxima) <= 14 and 23-max(maxima) >= 9
    found = defaultdict(list)
    pairs = []
    for k_even, evens in sorted(catalogues[0].items()):
        for k_odd, odds in sorted(catalogues[1].items()):
            if k_even + k_odd < 23:
                continue
            parity = 0 if len(evens) <= len(odds) else 1
            fixed, moving = (evens, odds) if parity == 0 else (odds, evens)
            cols = columns(22 + parity, moving)
            blocked = {}
            for pair, targets in mixed_rows(parity).items():
                excluded = 0
                for a,b in targets:
                    excluded |= cols[a] & cols[b]
                blocked[pair] = excluded
            live = (1 << len(moving))-1
            out = []
            for m in fixed:
                allowed = live
                for e, forbidden in blocked.items():
                    if m & e == e:
                        allowed &= ~forbidden
                        if not allowed:
                            break
                while allowed:
                    b = allowed & -allowed
                    neighbor = moving[b.bit_length()-1]
                    result = interleave(m, parity) | interleave(neighbor, 1-parity)
                    assert result.bit_count() == k_even + k_odd
                    assert not any(result & (result>>d) & (result>>(2*d)) & (result>>(3*d))
                                   for d in range(1,15))
                    out.append(result)
                    allowed ^= b
            found[k_even+k_odd].extend(out)
            pairs.append({"even": k_even, "odd": k_odd, "fixed_parity": parity,
                          "fixed_patterns": len(fixed), "moving_patterns": len(moving),
                          "solutions": len(out)})
    ordered = {k: sorted(v) for k,v in found.items() if v}
    assert all(len(set(v)) == len(v) for v in ordered.values())
    evidence = {"side_sizes": [{k:len(v) for k,v in side.items()} for side in catalogues],
                "width": 45, "minimum_population": 23, "side_maxima": maxima,
                "pairs": pairs, "solution_counts": {k:len(v) for k,v in ordered.items()},
                "sha256_of_sorted_decimal_lines": {k:sha256("".join(f"{m}\n" for m in v).encode()).hexdigest()
                                                   for k,v in ordered.items()}}
    return ordered, evidence


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare-23", type=Path, help="original 2,892 masks from W128 family23.zip")
    args = parser.parse_args()
    solutions, receipt = run()
    if args.compare_23:
        reference = list(map(int, args.compare_23.read_text().splitlines()))
        assert solutions[23] == sorted(reference) and len(set(reference)) == len(reference)
        receipt["original_23_by_set_equality"] = sha256(args.compare_23.read_bytes()).hexdigest()
    assert solutions[24] == [31804531573431, 32608170874599] and set(solutions) == {23, 24}
    print(json.dumps(receipt, indent=2, sort_keys=True))
