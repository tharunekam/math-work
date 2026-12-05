"""Project an original AP preorder onto a new signed guard.

Run with the original DIMACS file, a JSON source guard, one or more source
uint16 little-endian parts via --source, and a JSON target guard. Every new
subtree is proved with original arithmetic progressions only.
"""

import argparse
from array import array
from hashlib import sha256
import json
from pathlib import Path
import sys


ORIGINAL_SHA = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"


class Geometry:
    def __init__(self, data):
        if sha256(data).hexdigest() != ORIGINAL_SHA:
            raise ValueError("original DIMACS digest mismatch")
        rows = [list(map(int, line.split()))[:-1] for line in data.splitlines()
                if line.startswith(b"-") or line[:1].isdigit()]
        self.edges = [row for row in rows if row[0] > 0]
        self.masks = [sum(1 << x for x in row) for row in self.edges]
        self.endpoints = 0
        self.pairs = [0] * 279
        self.triples = [[0] * 279 for _ in range(279)]
        for row in rows:
            if row[0] > 0:
                continue
            cells = [-x for x in row]
            if len(cells) == 1:
                self.endpoints |= 1 << cells[0]
            elif len(cells) == 2:
                a, b = cells
                self.pairs[a] |= 1 << b
                self.pairs[b] |= 1 << a
            else:
                a, b, c = cells
                for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
                    self.triples[x][y] |= 1 << z
                    self.triples[y][x] |= 1 << z

    def mark_red(self, blues, x, reds):
        if blues & (1 << x):
            raise ValueError("red already excluded")
        blues |= self.pairs[x]
        for y in reds:
            blues |= self.triples[x][y]
        return blues

    def initial(self, literals):
        blues = self.endpoints
        for x in literals:
            if x < 0:
                blues |= 1 << (-x)
        mask = 0
        reds = []
        for x in literals:
            if x > 0:
                blues = self.mark_red(blues, x, reds)
                reds.append(x)
                mask |= 1 << x
        return blues, mask, reds


class IndexedProof:
    def __init__(self, geometry, words, source_guard):
        self.geometry = geometry
        self.words = words
        self.ends = array("I", [0]) * len(words)
        self.children = array("I", [0]) * len(words)
        offset = 0
        blue0, red0, reds = geometry.initial(source_guard)

        def index(blues, red_mask):
            nonlocal offset
            at = offset
            edge = words[at] - 1
            if not 0 <= edge < len(geometry.edges) or red_mask & geometry.masks[edge]:
                raise ValueError("invalid source ordinal")
            offset += 1
            for j, x in enumerate(geometry.edges[edge]):
                bit = 1 << x
                if blues & bit:
                    continue
                self.children[at] |= 1 << j
                next_blues = geometry.mark_red(blues, x, reds)
                reds.append(x)
                index(next_blues, red_mask | bit)
                reds.pop()
                blues |= bit
            self.ends[at] = offset

        index(blue0, red0)
        if offset != len(words):
            raise ValueError("source contains unused ordinals")

    def project(self, guard, max_repairs):
        geo = self.geometry
        blue0, red0, reds = geo.initial(guard)
        out = array("H")
        visits = 0
        repairs = 0

        def repair(blues, red_mask):
            nonlocal visits
            if visits >= max_repairs:
                raise ValueError("repair-node limit")
            visits += 1
            best = None
            best_size = 18
            for i, mask in enumerate(geo.masks):
                if mask & red_mask:
                    continue
                size = (mask & ~blues).bit_count()
                if size < best_size:
                    best, best_size = i, size
                    if size == 0:
                        break
            if best is None:
                raise ValueError("satisfying coloring in repair branch")
            out.append(best + 1)
            for x in geo.edges[best]:
                bit = 1 << x
                if blues & bit:
                    continue
                next_blues = geo.mark_red(blues, x, reds)
                reds.append(x)
                repair(next_blues, red_mask | bit)
                reds.pop()
                blues |= bit

        def visit(at, blues, red_mask):
            nonlocal repairs
            edge = self.words[at] - 1
            child = at + 1
            if red_mask & geo.masks[edge]:
                for j, x in enumerate(geo.edges[edge]):
                    if self.children[at] & (1 << j):
                        if red_mask & (1 << x):
                            visit(child, blues, red_mask)
                            return
                        child = self.ends[child]
                repairs += 1
                repair(blues, red_mask)
                return
            out.append(edge + 1)
            for j, x in enumerate(geo.edges[edge]):
                bit = 1 << x
                present = self.children[at] & (1 << j)
                if not blues & bit:
                    next_blues = geo.mark_red(blues, x, reds)
                    reds.append(x)
                    if present:
                        visit(child, next_blues, red_mask | bit)
                    else:
                        repairs += 1
                        repair(next_blues, red_mask | bit)
                    reds.pop()
                    blues |= bit
                if present:
                    child = self.ends[child]

        visit(0, blue0, red0)
        return out, {"repairs": repairs, "repair_words": visits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formula", type=Path)
    parser.add_argument("source_guard", type=json.loads)
    parser.add_argument("target_guard", type=json.loads)
    parser.add_argument("output", type=Path)
    parser.add_argument("--source", type=Path, nargs="+", required=True)
    parser.add_argument("--max-repairs", type=int, default=0)
    args = parser.parse_args()
    input_bytes = b"".join(part.read_bytes() for part in args.source)
    source = array("H")
    source.frombytes(input_bytes)
    if sys.byteorder != "little":
        source.byteswap()
    geometry = Geometry(args.formula.read_bytes())
    indexed = IndexedProof(geometry, source, args.source_guard)
    result, stats = indexed.project(args.target_guard, args.max_repairs)
    IndexedProof(geometry, result, args.target_guard)
    if sys.byteorder != "little":
        result.byteswap()
    data = result.tobytes()
    args.output.write_bytes(data)
    print(json.dumps(dict(stats, nodes=len(result), sha256=sha256(data).hexdigest())))


if __name__ == "__main__":
    main()
