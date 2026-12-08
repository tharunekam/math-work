"""Audit the exact H3 candidate by direct subset enumeration and integer arithmetic.

Run: python3 audit.py path/to/candidate.lean
The proof checker and the packed left matching programs are independent of this audit.
"""
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

EXPECTED_SOURCE = "efae68b0345e0f22c1ebc68d5c70055227e9136fd31d8f38756708d326d64d8e"
LOW45 = (1 << 45) - 1


def field(source, name):
    return re.search(r"^(?:private |abbrev |def )*(?:def )?" + name +
                     r" [^\n]*? := (.*)$", source, re.M).group(1)


def nat_list(source, name):
    return ast.literal_eval(field(source, name))


class Bits:
    def __init__(self, value):
        self.value = value
        self.used = 0

    def take(self, count):
        value = self.value % (1 << count)
        self.value >>= count
        self.used += count
        return value

    def varint(self, fuel):
        value = 0
        for group in range(fuel):
            chunk = self.take(6)
            value |= (chunk % 32) << (5 * group)
            if chunk < 32:
                return value
        raise ValueError("unterminated varint")


def code_tree(source, name):
    expr = field(source, name)
    tokens = re.findall(r"\.fork|\.value|readChunk|0x[0-9a-f]+|[0-9]+|\(|\)", expr)
    assert "".join(tokens) == "".join(expr.split())
    parts = iter(tokens)

    def chunk(bits, width, depth):
        assert depth > 0
        if bits.take(1):
            return bits.take(width)
        return chunk(bits, width, depth - 1), chunk(bits, width, depth - 1)

    def parse():
        assert next(parts) == "("
        op = next(parts)
        if op == ".value":
            result = int(next(parts))
        elif op == ".fork":
            result = parse(), parse()
        else:
            assert op == "readChunk"
            width, depth, word = int(next(parts)), int(next(parts)), int(next(parts), 16)
            bits = Bits(word)
            result = chunk(bits, width, depth)
            assert bits.value == 0
        assert next(parts) == ")"
        return result

    root = parse()
    assert next(parts, None) is None
    return root


def symbol(bits, tree):
    while isinstance(tree, tuple):
        tree = tree[bits.take(1)]
    return tree


def audit_right(source, capacities):
    geometry, weights = (code_tree(source, name) for name in ("geometry", "weights"))
    denominators = nat_list(source, "denominators")
    bank = set(nat_list(source, "bank"))
    assert all(capacities[n] == cap for n, cap in bank)
    stats = Counter()
    masks = []
    gaps = []

    def check(bits, depth, yes, no):
        assert depth > 0
        if bits.take(1):
            j = 45 + bits.take(6)
            assert 45 <= j < 90
            stats["split_nodes"] += 1
            check(bits, depth - 1, yes | (1 << j), no)
            check(bits, depth - 1, yes, no | (1 << j))
            return

        denominator = denominators[bits.take(4)]
        count = bits.take(7)
        assert denominator > 0
        coefficients = [0] * 90
        cost = 0
        for _ in range(count):
            key = symbol(bits, geometry)
            weight = 1 if denominator == 1 else (symbol(bits, weights) or denominator)
            width = key // 2610 + 1
            step = (key // 90) % 29 + 1
            start = key % 90
            assert (width, capacities[width]) in bank and start + (width - 1) * step < 90
            for j in range(start, start + width * step, step):
                coefficients[j] += weight
            cost += weight * capacities[width]
        slack = sum(max(0, denominator - c) for i, c in enumerate(coefficients) if not (no >> i) & 1)
        bonus = sum(max(0, c - denominator) for i, c in enumerate(coefficients) if (yes >> i) & 1)
        gap = 41 * denominator + bonus - cost - slack
        assert gap > 0
        gaps.append(gap)
        stats["dual_leaves"] += 1
        stats["affine_windows"] += count

    pages = re.findall(r"^def rows(\d+) := decode (\d+) 0 (0x[0-9a-f]+)$", source, re.M)
    assert len(pages) == 121
    for page_index, (page_id, rows, word) in enumerate(pages):
        assert int(page_id) == page_index
        bits = Bits(int(word, 16))
        mask = 0
        for _ in range(int(rows)):
            mask += bits.varint(10)
            assert mask <= LOW45 and mask.bit_count() == 23
            size = bits.varint(4)
            payload = Bits(bits.take(size))
            check(payload, 8, mask, LOW45 ^ mask)
            assert payload.value == 1 and payload.used + 1 == size, (page_id, mask, size, payload.used, payload.value)
            masks.append(mask)
        assert bits.value == 0
    assert masks == sorted(set(masks))
    stats["certificate_masks"] = len(masks)
    stats["minimum_integer_gap"] = min(gaps)
    return masks, dict(stats)


def prior_triples(width):
    # Each entry holds every earlier triple forming a 4-AP ending at j.
    return [[sum(1 << (j - k*d) for k in (1, 2, 3)) for d in range(1, j//3 + 1)]
            for j in range(width)]


def clean_masks(width, target, earlier_caps):
    triples = prior_triples(width)

    def visit(j, word, needed):
        if needed == 0:
            yield word
            return
        remaining = width - j
        cap = earlier_caps[remaining] if remaining < len(earlier_caps) else remaining
        if cap < needed:
            return
        yield from visit(j + 1, word, needed)
        if all(word & triple != triple for triple in triples[j]):
            yield from visit(j + 1, word | 1 << j, needed - 1)

    return visit(0, 0, target)


def spread(word, parity):
    return sum(1 << (2*j+parity) for j in range(word.bit_length()) if word & (1 << j))


def audit_left(capacities):
    # Inductively confirm every interval upper bound used in the affine windows.
    assert capacities[0] == 0
    for width, cap in enumerate(capacities[1:], start=1):
        assert next(clean_masks(width, cap + 1, capacities[:width]), None) is None

    layouts = []
    for p in range(2):
        transitions = []
        for d in range(1, 15, 2):
            for a in range(45 - 3*d):
                ap = list(range(a, a + 4*d, d))
                fixed = [j//2 for j in ap if j%2 == p]
                other = [j//2 for j in ap if j%2 != p]
                u, v = other
                transitions.append((sum(1 << j for j in fixed), u, v))
        layouts.append(transitions)

    all_masks = []
    profiles = {}
    for p in range(2):
        fixed_width, other_width = 23 - p, 22 + p
        triples = prior_triples(other_width)
        for rank in range(12, capacities[fixed_width] + 1):
            high = list(clean_masks(fixed_width, rank, capacities))
            profiles[f"parity{p}_rank{rank}"] = len(high)
            for fixed in high:
                conflicts = [0] * other_width
                for pair, u, v in layouts[p]:
                    if fixed & pair == pair:
                        conflicts[u] |= 1 << v
                        conflicts[v] |= 1 << u

                def visit(available, selected, needed):
                    if needed == 0:
                        all_masks.append(spread(fixed, p) | spread(selected, 1-p))
                        return
                    while available.bit_count() >= needed:
                        bit = available & -available
                        available ^= bit
                        j = bit.bit_length() - 1
                        if all(selected & t != t for t in triples[j]):
                            visit(available & ~conflicts[j], selected | bit, needed - 1)

                visit((1 << other_width) - 1, 0, 23 - rank)
    assert len(all_masks) == len(set(all_masks))
    return sorted(all_masks), profiles


def main(candidate):
    data = Path(candidate).read_bytes()
    assert sha256(data).hexdigest() == EXPECTED_SOURCE
    source = data.decode()
    capacities = nat_list(source, "capacities")
    right, stats = audit_right(source, capacities)
    left, profiles = audit_left(capacities)
    assert left == right
    print(json.dumps({"candidate_sha256": EXPECTED_SOURCE,
                      "left_half_width": 45, "left_half_size": 23, "right_half_bound": 17,
                      "interval_caps_verified_up_to": len(capacities) - 1, "profiles": profiles,
                      "directly_enumerated_left_masks": len(left),
                      "sorted_masks_sha256": sha256("\n".join(map(str, left)).encode()).hexdigest(),
                      **stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    main(sys.argv[1])
