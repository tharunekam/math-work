"""Restore saved tetrahedron census rows for the native and tuple-based verifiers."""
import argparse
import gzip
import json
import re
from itertools import combinations
from pathlib import Path


def restore(out, archives):
    out.mkdir(parents=True, exist_ok=True)
    stages = {}
    accepted = set()
    for path in archives:
        with gzip.open(path, "rt") as stream:
            raw = re.fullmatch(r"(map_s[0-9]+e[0-9]+)\.txt\.gz", path.name)
            records = {raw[1]: stream.read().splitlines()} if raw else json.load(stream)
        for key, rows in records.items():
            match = re.fullmatch(r"(map_)?s([0-9]+)e([0-9]+)", key)
            if not match or key in accepted:
                raise ValueError(f"Invalid or duplicate census row: {key}")
            accepted.add(key)
            (out / key).write_text("".join(row + "\n" for row in rows))
            if not match[1]:
                stages.setdefault(int(match[2]), []).append((int(match[3]), rows))
    triples = list(combinations(range(5), 3))
    quads = [sum(1 << triples.index(t) for t in combinations(q, 3)) for q in combinations(range(5), 4)]
    base = [format(mask, "010b")[::-1] for mask in range(1024)
            if mask.bit_count() == 7 and all(mask & q != q for q in quads)]
    (out / "s5").write_text("".join(row + "\n" for row in base))
    for n, blocks in stages.items():
        (out / f"s{n}").write_text("".join(row + "\n" for _, rows in sorted(blocks) for row in rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    parser.add_argument("archives", type=Path, nargs="+")
    opts = parser.parse_args()
    restore(opts.output, opts.archives)
