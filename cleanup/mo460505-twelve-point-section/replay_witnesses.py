"""Replay the five incidence traces for every table, hole orbit, and cyclic section."""
import argparse
import gzip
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


def trades_by_support(system):
    """Locate each six-point Pasch and exchange the two parity classes of triples."""
    result = set()
    for support in itertools.combinations(range(13), 6):
        six = set(support)
        contained = {t for t in system if set(t) <= six}
        if len(contained) != 4 or any(sum(x in t for t in contained) != 2 for x in six):
            continue
        pairs = {p for t in contained for p in itertools.combinations(t, 2)}
        compatible = {t for t in itertools.combinations(support, 3)
                      if all(p in pairs for p in itertools.combinations(t, 2))}
        alternate = compatible.difference(contained)
        assert len(alternate) == 4
        replacement = tuple(sorted(set(system).difference(contained).union(alternate)))
        assert len({p for t in replacement for p in itertools.combinations(t, 2)}) == 78
        result.add(replacement)
    return result


def automorphisms(system):
    product = [[None]*13 for _ in range(13)]
    for triple in system:
        for x, y, z in itertools.permutations(triple):
            product[x][y] = z
    start = next(t for t in itertools.combinations(range(13), 3) if t not in system)
    known = list(start)
    construction = []
    while len(known) < 13:
        for x, y in itertools.combinations(known, 2):
            z = product[x][y]
            if z not in known:
                construction.append((x,y,z))
                known.append(z)
                break
        else:
            raise AssertionError("generating triple did not span the system")
    permutations = []
    for triple in itertools.permutations(range(13), 3):
        if product[triple[0]][triple[1]] == triple[2]:
            continue
        image = dict(zip(start, triple))
        for x,y,z in construction:
            value = product[image[x]][image[y]]
            if value is None or value in image.values():
                break
            image[z] = value
        if len(image) == 13 and all(product[image[x]][image[y]] == image[z] for x,y,z in system):
            permutations.append(tuple(image[i] for i in range(13)))
    return permutations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--pasch-trades", action="store_true",
                        help="verify the 52 one-trade noncyclic sections")
    args = parser.parse_args()
    raw = args.catalogue.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "5ba78e042242b3eb37dd882834e214172cfd4561"
    catalog = {e["starters"][0]: e["factors"] for e in json.loads(raw)}
    systems = sections()
    assert len(catalog) == 14 and len(systems) == 4
    if args.pasch_trades:
        marked = [trades_by_support(s) for s in systems]
        assert [len(group) for group in marked] == [13]*4
        systems = sorted(set.union(*marked))
        assert len(systems) == 52 and all(len(trades_by_support(s)) == 8 for s in systems)
        pool = set(systems)
        for system in systems:
            translate = tuple(sorted(tuple(sorted((x+1) % 13 for x in t)) for t in system))
            assert translate in pool
            group = automorphisms(system)
            assert len(group) == 6
            point_stabilizers = [sum(p[i] == i for p in group) for i in range(13)]
            assert sorted(point_stabilizers) == [1]*6 + [2]*6 + [6]
    for factors in catalog.values():
        def translated(x):
            return 13 if x == 13 else (x+1) % 13
        for i, factor in enumerate(factors):
            image = {tuple(sorted((translated(x),translated(y)))) for x,y in factor}
            assert image == {tuple(sorted(e)) for e in factors[(i+1) % 13]}
    orbits = [(0,13), *((0,d) for d in range(1,7))]
    pending = set(itertools.product(catalog, orbits, range(len(systems))))
    total = 0
    if args.certificates.suffix == ".gz":
        data = gzip.decompress(args.certificates.read_bytes())
    else:
        data = args.certificates.read_bytes()
    for first, holes, system_id, ordinary, exceptional, encoded in json.loads(data):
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
    assert not pending and total == 14*7*len(systems)
    print(f"Verified {total} five-trace certificates on 14 tables, seven pair orbits and {len(systems)} sections.")
    if args.pasch_trades:
        print("Eight Pasch configurations on each section. Point stabilizer orders 1, 2, 6 occur 6, 6, 1 times.")
    print("Verified the order-thirteen action on every table. The seven pair orbits cover all 91 punctures.")


if __name__ == "__main__":
    main()
