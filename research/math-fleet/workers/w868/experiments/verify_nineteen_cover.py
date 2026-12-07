#!/usr/bin/env python3
"""Verify, without a colouring search, all C(22,4) explicit positive certificates."""
import argparse
import hashlib
import itertools
import json
import math
import re
from pathlib import Path


def verify(faces_source: Path, data_source: Path):
    source = faces_source.read_text()
    data = data_source.read_text()
    fm = re.search(r"private def faceTable[^\n]*?#\[(.*?)\], rfl", source, re.S)
    if not fm:
        raise ValueError("NonfoldData.faceTable absent")
    faces = [tuple(map(int, r)) for r in re.findall(r"\((\d+),\s*(\d+),\s*(\d+)\)", fm[1])]
    if len(faces) != 22 or any(len(set(t)) != 3 or not all(0 <= x < 29 for x in t) for t in faces):
        raise ValueError("unexpected source incidence table")

    def array(name):
        m = re.search(r"def " + name + r" : Array Nat := #\[(.*?)\]", data, re.S)
        if not m or not re.fullmatch(r"[\s\d,]+", m[1]):
            raise ValueError("invalid frozen natural array " + name)
        return list(map(int, re.findall(r"\d+", m[1])))

    rows, selectors = array("certificates"), array("selectors")
    if (len(rows), len(selectors)) != (715, 229):
        raise ValueError("wrong corpus length")
    colours, exceptions, histogram = [], [], {}
    for j, row in enumerate(rows):
        faults = {(row >> (5*k)) & 31 for k in range(4)}
        c = [(row >> (20+2*e)) & 3 for e in range(29)]
        actual = {i for i, f in enumerate(faces) if len({c[e] for e in f}) != 3}
        if max(c) > 2 or row >> 78 or faults != actual:
            raise ValueError(f"invalid candidate {j}")
        colours.append(c)
        exceptions.append(actual)
        histogram[len(actual)] = histogram.get(len(actual), 0) + 1
    seen, witnesses = set(), 0
    for omit in itertools.combinations(range(22), 4):
        rank = sum(math.comb(v, k+1) for k, v in enumerate(omit))
        j = (selectors[rank//32] >> (10*(rank%32))) & 1023
        if rank in seen or j >= len(rows) or not exceptions[j].issubset(omit):
            raise ValueError(f"invalid lookup {omit} at {rank}")
        seen.add(rank)
        for i, f in enumerate(faces):
            if i not in omit:
                if len({colours[j][e] for e in f}) != 3:
                    raise ValueError(f"nonrainbow retained face {i} on entry {rank}")
                witnesses += 1
    if seen != set(range(math.comb(22,4))) or witnesses != 131670:
        raise ValueError("incomplete coverage")
    return {"source_sha256": hashlib.sha256(source.encode()).hexdigest(),
            "data_sha256": hashlib.sha256(data.encode()).hexdigest(),
            "candidate_count": len(rows), "fault_histogram": histogram,
            "four_deletion_sets": len(seen), "retained_face_witnesses": witnesses}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("faces_source", type=Path)
    p.add_argument("data_source", type=Path)
    v = p.parse_args()
    print(json.dumps(verify(v.faces_source, v.data_source), sort_keys=True))
