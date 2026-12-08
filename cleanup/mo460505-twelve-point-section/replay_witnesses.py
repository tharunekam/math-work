"""Replay the five incidence traces for every table, hole orbit, and cyclic section."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path


def orbit(triple):
    return {tuple(sorted((x+d) % 13 for x in triple)) for d in range(13)}


def sections():
    orbits = {min(orbit(t)) for t in itertools.combinations(range(13), 3)}
    targets = set(itertools.combinations(range(13), 2))
    solutions = []
    for a,b in itertools.combinations(sorted(orbits), 2):
        lines = sorted(orbit(a) | orbit(b))
        pairs = [e for t in lines for e in itertools.combinations(t, 2)]
        if len(pairs) == len(targets) and set(pairs) == targets:
            solutions.append(lines)
    return solutions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("certificates", type=Path)
    args = parser.parse_args()
    raw = args.catalogue.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "5ba78e042242b3eb37dd882834e214172cfd4561"
    catalog = {e["starters"][0]: e["factors"] for e in json.loads(raw)}
    systems = sections()
    assert len(catalog) == 14 and len(systems) == 4
    for factors in catalog.values():
        def translated(x):
            return 13 if x == 13 else (x+1) % 13
        for i, factor in enumerate(factors):
            image = {tuple(sorted((translated(x),translated(y)))) for x,y in factor}
            assert image == {tuple(sorted(e)) for e in factors[(i+1) % 13]}
    orbits = [(0,13), *((0,d) for d in range(1,7))]
    pending = set(itertools.product(catalog, orbits, range(4)))
    total = 0
    for first, holes, system_id, ordinary, exceptional, encoded in json.loads(args.certificates.read_text()):
        pending.remove((first,tuple(holes),system_id))
        assert ordinary > 0 and exceptional >= 4
        assert len(encoded) == 5
        survivors = set(range(14)).difference(holes)
        blocks = [
            ({s}, survivors.intersection(pair))
            for s, factor in enumerate(catalog[first]) for pair in factor
        ] + [(set(triple),set()) for triple in systems[system_id]]
        common, = [i for i,(s,h) in enumerate(blocks) if len(s) == 1 and not h]
        others = set()
        for i, value in enumerate(encoded):
            mask = int(value,16)
            assert mask >= 0 and mask.bit_length() <= len(blocks) and not mask >> common & 1
            active = [b for b in range(len(blocks)) if mask >> b & 1]
            assert others.isdisjoint(active)
            others.update(active)
            points = [p for b in [common,*active] for p in blocks[b][0]]
            vertices = [v for b in [common,*active] for v in blocks[b][1]]
            assert sorted(points) == list(range(13))
            assert sorted(vertices) == sorted(survivors)
            assert sum(len(blocks[b][0]) == 3 for b in active) == (2 if i == 0 else 1)
        total += 1
    assert not pending and total == 392
    print(f"Verified {total} five-trace certificates on all 14 tables, seven pair orbits and four cyclic sections.")
    print("Verified the order-thirteen action on every table. The seven pair orbits cover all 91 punctures.")


if __name__ == "__main__":
    main()
