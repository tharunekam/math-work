"""Rewrite the seed19 H3 submission with kernel-evaluable natural-number data.

Usage: python3 pack_seed19.py ORIGINAL.lean PACKED.lean [--bridge SemanticToH3.lean]
Pass the corrected bridge at d028eeb2e2ae04cbd373754fe6e01abef5331328 to
reproduce the archived Seed19Packed.lean with its corrected finite-set adapter.
The input is the fully assembled candidate at math-work commit
afa62ea03b0556ffa517d73315a04252790f3ea3. The output uses the same semantic
bridge and RUP checker. Each row is replayed before and after hint reordering.
"""

from collections import Counter
from hashlib import sha256
from heapq import heappop, heappush
from itertools import pairwise
from pathlib import Path
import argparse
import re

ALPHABET = {chr(c): i for i, c in enumerate(
    [n for n in range(33, 121) if n not in (34, 39, 92)])}
CAP_BYTES = 512 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows(source, key, width):
    result = []
    pages = re.findall(rf"^def {key}\d+ : Array String := #\[(.*)\]$", source, re.M)
    for page in pages:
        for encoded in re.findall(r'"([^"]*)"', page):
            word = 0
            for char in encoded:
                word = 85 * word + ALPHABET[char]
            row = []
            while word > 1:
                row.append(word % (1 << width))
                word >>= width
            require(word == 1, "missing input row sentinel")
            result.append(row)
    return result


def dependencies(claim, hints, rows, bound):
    """For each checked step, identify earlier steps making its literals false."""
    causes = dict.fromkeys(claim, -1)
    edges = []
    for position, row_id in enumerate(hints):
        require(0 <= row_id < bound, f"forward edge in row {bound}")
        clause = rows[row_id]
        require(all(lit ^ 1 not in causes for lit in clause), "satisfied hint")
        free = [lit for lit in clause if lit not in causes]
        require(len(free) == int(position != len(hints) - 1), f"invalid RUP row {bound}")
        edges.append({causes[lit] for lit in clause if causes.get(lit, -1) >= 0})
        if free:
            causes[free[0] ^ 1] = position
    require(hints, f"no conflict in row {bound}")
    return edges


def reorder(claim, hints, rows, bound):
    edges = dependencies(claim, hints, rows, bound)
    children = [[] for _ in hints]
    remaining = [len(parents) for parents in edges]
    ready = []
    for index, parents in enumerate(edges):
        if not parents:
            heappush(ready, (hints[index], index))
        for parent in parents:
            children[parent].append(index)
    output = []
    while ready:
        row_id, index = heappop(ready)
        output.append(row_id)
        for child in children[index]:
            remaining[child] -= 1
            if not remaining[child]:
                heappush(ready, (hints[child], child))
    require(len(output) == len(hints), "cyclic hint dependencies")
    dependencies(claim, output, rows, bound)
    return output


def compress(rows):
    """Replace common adjacent tokens, retaining pair rules in topological order."""
    base = 1 + max(map(max, rows))
    rules = []
    heights = [0] * base
    streams = [r.copy() for r in rows]
    for _ in range(36):
        freq = Counter(pair for r in streams for pair in pairwise(r))
        pairs = [p for p, count in sorted(freq.items(), key=lambda v: (-v[1], v[0]))
                 if count >= 3][:256]
        if not pairs:
            break
        selected = set(pairs)
        new_ids = {}
        for idx, row in enumerate(streams):
            out = []
            i = 0
            while i < len(row):
                pair = tuple(row[i:i+2])
                if pair not in selected:
                    out.append(row[i])
                    i += 1
                    continue
                if pair not in new_ids:
                    new_ids[pair] = base + len(rules)
                    rules.append(pair)
                    heights.append(1 + max(heights[x] for x in pair))
                out.append(new_ids[pair])
                i += 2
            streams[idx] = out
        if not new_ids:
            break
    def expand(token):
        if token < base:
            return (token,)
        left, right = rules[token-base]
        return (*expand(left), *expand(right))
    for original, compact in zip(rows, streams):
        require(original == [t for s in compact for t in expand(s)], "pair expansion mismatch")
    return streams, base, rules, max(heights)


def pack(row, width):
    word = 1
    for value in reversed(row):
        require(0 <= value < 1 << width, "packed value overflow")
        word = (word << width) + value
    return word


def table(name, values, page_size):
    pages = [values[i:i+page_size] for i in range(0, len(values), page_size)]
    lines = []
    for i, page in enumerate(pages):
        data = ",".join(hex(v) for v in page)
        lines.append(f"def {name}{i} : Array Nat := #[{data}]")
    def select(lo, hi):
        if hi - lo == 1:
            return f"{name}{lo}"
        mid = (lo + hi) // 2
        return f"(if i < {mid*page_size} then {select(lo, mid)} else {select(mid, hi)})"
    lines.append(f"def {name}Read (i : Nat) : Nat := ({select(0, len(pages))}).getD "
                 f"(i % {page_size}) 0")
    return "\n".join(lines) + "\n"


def transform(source):
    rows, hints = read_rows(source, "lit", 11), read_rows(source, "reason", 14)
    boundary = len(rows) - len(hints)
    require((boundary, len(hints), sum(map(len, hints))) == (4908, 3960, 92837),
            "input does not have the seed19 certificate dimensions")
    require(not rows[-1], "last learned clause must be empty")
    sorted_hints = [reorder(rows[boundary+i], h, rows, boundary+i) for i, h in enumerate(hints)]
    streams, base, rules, depth = compress(sorted_hints)
    require((base, len(rules), depth, sum(map(len, streams))) == (8867, 4563, 7, 55866),
            "unexpected seed19 grammar")
    require(max(map(len, rows)) <= 28 and max(map(len, streams)) <= 109, "row fuel exceeded")
    lit = table("lit", [pack(r, 11) for r in rows], 128)
    reason = table("reason", [pack(r, 14) for r in streams], 128)
    grouped = [pack([t for pair in rules[i:i+16] for t in pair], 14)
               for i in range(0, len(rules), 16)]
    dictionary = table("pair", grouped, 64)
    decoder = f"""def unroll (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x <= 1 then [] else (x % (2^width)) :: unroll width n (x / (2^width))
def expand : Nat → Nat → List Nat → List Nat
  | 0, t, tail => t :: tail
  | n+1, t, tail =>
    if t < {base} then t :: tail else
    let k := t - {base}
    let pair := pairRead (k / 16) >>> (28 * (k % 16))
    expand n (pair % 16384) (expand n ((pair >>> 14) % 16384) tail)
def db (i : Nat) := unroll 11 28 (litRead i)
def hints (i : Nat) := (unroll 14 109 (reasonRead (i - {boundary}))).foldr (expand {depth}) []
def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
"""
    output = (source[:source.index("def digit ")] + lit + reason + dictionary + decoder +
              source[source.index("def rowOK "):])
    data = output.encode()
    require(b'"' not in data and len(data) <= CAP_BYTES, "submission exceeds content limits")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bridge", type=Path,
                        help="replace the original W93Bridge block before packing")
    args = parser.parse_args()
    source = args.source.read_text()
    if args.bridge is not None:
        opening, closing = "namespace W93Bridge", "end W93Bridge"
        replacement = args.bridge.read_text()
        for text in (source, replacement):
            require(text.count(opening) == text.count(closing) == 1, "unexpected bridge boundaries")
        lo, hi = source.index(opening), source.index(closing) + len(closing)
        start, stop = replacement.index(opening), replacement.index(closing) + len(closing)
        source = source[:lo] + replacement[start:stop] + source[hi:]
    data = transform(source)
    args.output.write_bytes(data)
    print(f"{len(data)} UTF-8 bytes; SHA-256 {sha256(data).hexdigest()}")
