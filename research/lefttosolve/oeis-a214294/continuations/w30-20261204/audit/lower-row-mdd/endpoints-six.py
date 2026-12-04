"""Rebuild the complete m6 endpoint graph from the unrestricted upper family."""
import hashlib
import json
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
import zlib


def grouping(catalogue):
    families = json.loads(zlib.decompress(catalogue))
    masks = set.union(*(set(families[k]["physical"]) for k in ("23", "24", "33")),
                      *(set(q["masks"]) for q in families["two_spine"]))
    assert len(masks) == 68770
    prefixes = defaultdict(set)
    for raw in masks:
        m = int(raw, 16)
        word = tuple(((m >> j) & 1) + 2 * ((m >> (33+j)) & 1) for j in range(33))
        prefixes[word[:18]].add(word[18:])
    groups = defaultdict(set)
    for p, suffixes in prefixes.items():
        groups[(p[16:], tuple(sorted(suffixes)))].add(p[:16])
    assert len(groups) == 1180
    return groups


def word(w):
    return str(sum(d << (2*j) for j, d in enumerate(w)))


def run(catalogue, out, cpp):
    raw = catalogue.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == "540ee3e623efc37503fc6ac08aa28662b31ac6ff"
    groups = grouping(raw)
    rows = [str(len(groups))]
    for (seam, suffixes), prefixes in sorted(groups.items()):
        head = [str(seam[0]), str(seam[1]), str(len(prefixes)), str(len(suffixes))]
        left = [word(p+seam) for p in sorted(prefixes)]
        right = [word(reversed(seam+q)) for q in suffixes]
        rows.append(" ".join(head + left + right))
    out.mkdir(parents=True, exist_ok=False)
    subprocess.run(["g++", "-std=c++20", "-O3", str(cpp), "-o", str(out/"endpoints")], check=True)
    subprocess.run([str(out/"endpoints")], cwd=out, input="\n".join(rows)+"\n", text=True, check=True)
    dag = (out/"dag").read_bytes()
    assert len(dag) == 549800
    print("raw", len(dag), "zlib", len(zlib.compress(dag, 9)), "sha256", hashlib.sha256(dag).hexdigest())


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]).resolve(), Path(__file__).with_name("endpoints-six.cpp").resolve())
