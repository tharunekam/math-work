"""Test the five exterior pencils of an empty-fiber block with four exceptional points."""
import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from pathlib import Path
from multiprocessing import Pool
from check_completions import CATALOGUE_BLOB, compare_factorization, edge


def cyclic_sections():
    """Enumerate all marked STS(13) invariant under addition of one modulo 13."""
    residues = range(13)

    def translate(line, step):
        return tuple(sorted((x + step) % 13 for x in line))

    lines = itertools.combinations(residues, 3)
    orbits = sorted({min(translate(line, d) for d in residues) for line in lines})
    systems = []
    for starters in itertools.combinations(orbits, 2):
        section = sorted(translate(t, d) for t in starters for d in residues)
        covered = {e for t in section for e in itertools.combinations(t, 2)}
        if len(covered) == 78:
            systems.append((starters, section))
    assert len(systems) == 4
    return systems


def block_rows(factors, holes):
    rows = [[tuple(x for x in e if x not in holes) for e in factor] for factor in factors]
    empty = [(s, j) for s, row in enumerate(rows) for j, b in enumerate(row) if not b]
    assert len(empty) == 1
    special, _ = empty[0]
    return rows, special


def enumerate_pencils(rows, section, special, ordinary):
    # Block indices 0..90 are in row/slot order. The 26 section trisecants
    # receive indices 91..116. The common block E is omitted from every mask.
    survivors = {x for row in rows for fiber in row for x in fiber}
    vertex_mask = sum(1 << x for x in survivors)
    pencils = []
    counts = 2 if ordinary else 1
    for chosen in itertools.combinations(range(26), counts):
        secant_colors = {x for index in chosen for x in section[index]}
        if special in secant_colors or len(secant_colors) != 3*counts:
            continue
        available = set(range(13)).difference(secant_colors, {special})
        columns = vertex_mask | sum(1 << (14+s) for s in available)
        by_column = defaultdict(list)
        for s in available:
            for j, fiber in enumerate(rows[s]):
                if ordinary and len(fiber) != 2:
                    continue
                cover = (1 << (14+s)) | sum(1 << x for x in fiber)
                physical = 1 << (7*s+j)
                for k in (14+s, *fiber):
                    by_column[1 << k].append((cover, physical))

        def place(remaining, used):
            if not remaining:
                pencils.append(used)
                return
            scan = remaining
            best = None
            while scan:
                column = scan & -scan
                scan ^= column
                options = [(cover, b) for cover, b in by_column[column]
                           if cover & remaining == cover]
                if not options:
                    return
                if best is None or len(options) < len(best):
                    best = options
                    if len(best) == 1:
                        break
            for cover, b in best:
                place(remaining ^ cover, used | b)

        place(columns, sum(1 << (91+t) for t in chosen))
    return pencils


def first_witness(rows, exceptional, ordinary):
    singles = sum(1 << (7*s+j) for s,row in enumerate(rows)
                  for j, fiber in enumerate(row) if len(fiber) == 1)
    assert singles.bit_count() == 24
    by_double = {1 << j: [] for j in range(91) if singles & (1 << j)}
    for p in exceptional:
        assert (p & singles).bit_count() == 6
        for bit, options in by_double.items():
            if p & bit:
                options.append(p)

    def extend(available, used, selected):
        if not available:
            return tuple(selected)
        choices = min(([p for p in by_double[bit] if not used & p]
                       for bit in by_double if available & bit), key=len)
        for p in choices:
            witness = extend(available ^ (p & singles), used | p, [*selected,p])
            if witness is not None:
                return witness
        return None

    for normal in ordinary:
        assert not normal & singles
        found = extend(singles, normal, [normal])
        if found is not None:
            assert len(found) == 5
            return found
    return None


def check_witness(rows, section, special, witness):
    """Reconstruct all pencil incidences from block identifiers alone."""
    assert len(witness) == 5
    common = next(7*special+j for j, b in enumerate(rows[special]) if not b)
    used = set()
    for i, mask in enumerate(witness):
        ids = [b for b in range(117) if mask & (1 << b)]
        assert len(ids) == mask.bit_count() and not used.intersection(ids)
        used.update(ids)
        colors, vertices, line_count = [], [], 0
        for block in [common, *ids]:
            if block >= 91:
                colors.extend(section[block-91])
                line_count += 1
            else:
                row, slot = divmod(block, 7)
                colors.append(row)
                vertices.extend(rows[row][slot])
        assert sorted(colors) == list(range(13)) and line_count == (2 if i == 0 else 1)
        survivors = sorted({x for row in rows for fiber in row for x in fiber})
        assert sorted(vertices) == survivors


def test_configuration(case):
    entry, holes, section_id, section = case
    factors = [[edge(*pair) for pair in f] for f in entry["factors"]]
    compare_factorization(factors, range(14))
    rows, special = block_rows(factors, holes)
    ordinary = enumerate_pencils(rows, section, special, True)
    exceptional = enumerate_pencils(rows, section, special, False)
    witness = first_witness(rows, exceptional, ordinary)
    if witness:
        check_witness(rows, section, special, witness)
    return [entry["starters"][0], list(holes), section_id,
            len(ordinary), len(exceptional), [format(p,"x") for p in witness] if witness else None]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("witness_file", type=Path)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    data = args.catalogue.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == CATALOGUE_BLOB
    catalog = json.loads(data)
    systems = cyclic_sections()
    representatives = [(0, 13), *((0,d) for d in range(1,7))]
    cases = [(entry, h, j, sts) for entry in catalog
             for h in representatives for j, (_, sts) in enumerate(systems)]
    with Pool(args.workers) as pool:
        results = list(pool.imap(test_configuration, cases))
    args.witness_file.write_text(json.dumps(results,separators=(",", ":")) + "\n")
    print("marked sections", len(systems), "table-and-hole-orbit inputs", len(results))
    print("five-pencil witnesses", sum(row[-1] is not None for row in results))
    print("ordinary candidates range", min(r[3] for r in results), max(r[3] for r in results))
    print("exceptional candidates range", min(r[4] for r in results), max(r[4] for r in results))


if __name__ == "__main__":
    main()
