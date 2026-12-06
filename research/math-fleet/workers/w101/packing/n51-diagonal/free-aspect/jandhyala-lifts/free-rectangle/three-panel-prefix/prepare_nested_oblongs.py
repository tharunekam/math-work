"""Prepare the exact square roots and physical oblong replacements for MO314229."""
import base64
import hashlib
import json
import math
from pathlib import Path
import subprocess
import sys
import zlib

from load_corpus import load_corpus

HERE = Path(__file__).resolve().parent
REPO = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())


def blob(sha):
    raw = subprocess.check_output(["git", "-C", str(REPO), "cat-file", "blob", sha])
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != sha:
        raise ValueError(f"incorrect source blob: {sha}")
    return raw


def area(mask):
    total = 0
    while mask:
        low = mask & -mask
        label = low.bit_length()
        total += label * (label + 1)
        mask -= low
    return total


def prepare(extended=False, triples=False, all_boards=False):
    source = json.loads((HERE / "corpus-1445768.json").read_text())
    squares, _ = load_corpus(source, REPO)
    extension = json.loads((HERE / "two-square-1452589.json").read_text())
    for part in extension["independent_extension"]["source"]:
        for entry in json.loads(blob(part["blob"]))["squares"]:
            width, height, mask = entry[0].split("/")
            if width != height:
                raise ValueError("unexpected oblong in square extension")
            squares.add(int(mask, 16))
    if len(squares) != 1452589:
        raise ValueError(f"incorrect root count: {len(squares)}")

    old = json.loads((HERE / "independent-oblong-refinements-280.json").read_text())
    cases = [row for row in old["coverage"] if extended or row["n"] <= 52]
    roots = {side: [] for row in cases for side in row["sides"]}
    if all_boards:
        for side in range(2, math.isqrt(52*53*54//3)+1, 2):
            roots.setdefault(side, [])
    triple_cases = {}
    if triples:
        for n in range(2, 53):
            total = n*(n+1)*(n+2)//3
            rows = []
            for a in range(2, math.isqrt(total//3)+1, 2):
                for b in range(a, math.isqrt((total-a*a)//2)+1, 2):
                    gap = total-a*a-b*b
                    c = math.isqrt(gap)
                    if c >= b and c*c == gap and c % 2 == 0:
                        rows.append([a,b,c])
                        for side in (a,b,c):
                            roots.setdefault(side, [])
            if rows:
                triple_cases[n] = rows
    for mask in squares:
        area_value = area(mask)
        side = math.isqrt(area_value)
        if side * side != area_value:
            raise ValueError("square inventory with nonsquare area")
        if side in roots:
            roots[side].append(format(mask, "x"))
    for row in cases:
        for side, previous in zip(row["sides"], [row["left"], row["right"]]):
            if len(roots[side]) != previous["total"]:
                raise ValueError(f"incorrect count of roots of side {side}")

    rectangles = old["rectangles"]
    domains = {k: set() for k, _ in rectangles["oblong_shapes"]}
    for k in range(1, 53):
        domains[k].add(1 << (k - 1))
    for _, sha, expected in rectangles["shards"]:
        lines = zlib.decompress(base64.b64decode(blob(sha)), -15).splitlines()
        if len(lines) != expected:
            raise ValueError(f"incorrect rectangular shard: {sha}")
        for line in lines:
            w, h, mask = line.split()
            k = int(w)
            if int(h) == k + 1:
                domains[k].add(int(mask, 16))
    extra = json.loads(blob("10760de4a67a426f6181e36bc260de681f6ad4a8"))
    for w, h, mask, *_ in extra["rows"]:
        if h == w + 1:
            domains[w].add(int(mask, 16))
    for k, expected in rectangles["oblong_shapes"]:
        if len(domains[k]) != expected or any(area(m) != k*(k+1) for m in domains[k]):
            raise ValueError(f"incorrect physical oblong domain for {k}")
    if extended:
        supplement = json.loads(blob("f435288b25e2dff21e7dbce23b97c609719094bd"))
        for k, inventories in enumerate(supplement["rules"]):
            if k:
                domains[k].add(1 << (k - 1))
                domains[k].update(int(mask,16) for mask in inventories)
        if sum(map(len,domains.values())) != 28544:
            raise ValueError("incorrect expanded oblong domain")
    return {"catalogue": len(squares), "raw_oblongs": sum(map(len,domains.values())),
            "triples": triple_cases, "cases": [[row["n"], *row["sides"]] for row in cases], "roots": roots,
            "rules": [[k, sorted(format(m,"x") for m in choices)] for k, choices in domains.items()]}


if __name__ == "__main__":
    Path(sys.argv[1]).write_text(json.dumps(prepare(any(v in sys.argv[2:] for v in ("--extended", "--three", "--all")), "--three" in sys.argv[2:], "--all" in sys.argv[2:]), separators=(",", ":")))
