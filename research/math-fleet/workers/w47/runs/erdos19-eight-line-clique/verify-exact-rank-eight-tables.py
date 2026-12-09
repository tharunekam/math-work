"""Verify each published packed numerator as an exact coloring and a tight star."""
import json
from pathlib import Path
import re

root = Path(__file__).parent
source = (root / "EightColorTables.lean").read_text(encoding="utf-8")
examples = {tuple(map(int, line.split(","))) for line in
            (root / "rank-eight-masks.csv").read_text().splitlines()}
seen = set()
histogram = {}
lines_checked = 0
blocks = re.findall(r"^def table(10|11)_\d+ : List Entry := \[(.*?)^\]", source, re.M | re.S)
for count, body in blocks:
    limit = int(count)
    entries = re.findall(r"\(\[([\d,]+)\],(0x[\da-f]+),(\d+)\)", body)
    if not entries:
        raise ValueError("empty coloring block")
    for text, packed, vertex in entries:
        large = tuple(map(int,text.split(",")))
        if large in seen or large not in examples or len(large) != 8:
            raise ValueError(("invalid or duplicate model",large))
        seen.add(large)
        code = int(packed, 16)
        vertex = int(vertex)
        lines = list(large)
        for i in range(13):
            for j in range(i):
                pair = (1 << i) | (1 << j)
                hits = sum((line & pair) == pair for line in large)
                if hits > 1:
                    raise ValueError(("nonlinear", large, pair))
                if hits == 0:
                    lines.append(pair)
        if len(set(lines)) != len(lines) or len(lines) < 55:
            raise ValueError(("completion",large))
        buckets = [0]*limit
        for line in lines:
            color = code % 16
            code //= 16
            if color >= limit or (buckets[color] & line):
                raise ValueError(("intersecting color", large, line, color))
            buckets[color] |= line
        if code or vertex >= 13 or sum((line >> vertex) & 1 for line in lines) != limit:
            raise ValueError(("star or trailing nibble",large,vertex))
        histogram[limit] = histogram.get(limit,0) + 1
        lines_checked += len(lines)
assert examples == seen and histogram == {10:8,11:231} and lines_checked == 13411
print(json.dumps({"models":len(seen),"decoded_lines":lines_checked,
                  "exact_chromatic_indices":histogram,"verified_point_stars":len(seen)},sort_keys=True))
