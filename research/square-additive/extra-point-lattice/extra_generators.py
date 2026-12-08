"""Build exact three-square Mordell--Weil generators for the asymmetric rectangles."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import argparse
import json


def root(value):
    value = Fraction(value)
    if value < 0:
        return None
    a, b = isqrt(value.numerator), isqrt(value.denominator)
    return Fraction(a, b) if a*a == value.numerator and b*b == value.denominator else None


def chart_inputs(seeds):
    charts = []
    for seed_id, (_, _, metadata) in enumerate(seeds):
        a, b, c, _ = metadata["cell_roots"]
        low, high = (a*a, b*b) if metadata["transposed"] else (0, c*c-a*a)
        gap = high-low
        columns = sorted({Fraction(x)-low for x in metadata["original_five_labels"]} - {0, gap})
        rows = sorted(Fraction(x)+low for x in metadata["original_four_offsets"])
        assert len(columns) == 3 and len(rows) == 4
        for j in range(3):
            third = columns[j]
            other = [columns[k] for k in range(3) if k != j]
            charts.append((seed_id, low, gap, third, other, rows))
    return charts


def key(gap, value):
    denominator = isqrt(value.denominator)
    assert denominator**2 == value.denominator
    return gap, value.numerator, denominator


def load_hits(file, triples):
    hits = defaultdict(list)
    counts = Counter()
    gaps = []
    for line in file.read_text().splitlines():
        kind, *raw = line.split()
        data = list(map(int, raw))
        if kind == "gap":
            gaps.append(data[0])
            for label, value in zip(("primitive_pair_rows", "triple_square_tests", "triple_hits"), data[1:], strict=True):
                counts[label] += value
            continue
        idx, n, q = data
        hits[triples[idx]].append((n, q))
    assert len(gaps) == len(set(gaps)) == len({t[0] for t in triples})
    assert counts["triple_hits"] == sum(map(len, hits.values()))
    return hits, counts


def prepare(source, workspace):
    raw = source.read_bytes()
    charts = chart_inputs(json.loads(raw))
    triples = sorted({key(gap, third) for _, _, gap, third, _, _ in charts})
    (workspace/"triples.in").write_text("".join(
        f"{gap} {idx} {a} {b}\n" for idx, (gap, a, b) in enumerate(triples)))
    return raw, charts, triples


def generators(raw, charts, triples, results, workspace):
    hits, counts = load_hits(results, triples)
    output = []
    four, five = [], []
    distribution = Counter()
    for curve_id, (seed_id, low, gap, third, other, rows) in enumerate(charts):
        triple = key(gap, third)
        points = set(hits[triple])
        known = []
        for x in rows:
            r = root(x)
            assert r is not None and (r.numerator, r.denominator) in points
            known.append((r.numerator, r.denominator))
        new = sorted(points-set(known), key=lambda p: (p[1], p[0]))
        distribution[len(new)] += 1
        counts["chart_generators_beyond_original_four"] += len(new)
        converted = []
        for n, q in known + new:
            x = Fraction(n*n, q*q)
            assert root(x+gap) is not None and root(x+third) is not None
            j = isqrt(n*n+gap*q*q)
            k = isqrt(n*n*triple[2]**2+third.numerator*q*q)
            assert j*j == n*n+gap*q*q and k*k == n*n*triple[2]**2+third.numerator*q*q
            converted.append((n, q, j, k))
            if (n, q) in known:
                continue
            more = [root(x+v) is not None for v in other]
            if any(more):
                cols = [Fraction(0), Fraction(gap), third, *other]
                entry = dict(seed=seed_id, curve=curve_id, original_offset=str(x-low),
                    matching_original_labels=[str(c+low) for c in cols if root(x+c) is not None])
                (five if all(more) else four).append(entry)
        header = [curve_id, gap, triple[1], triple[2]]
        for v in other:
            _, numerator, denominator = key(gap, v)
            header.extend((numerator, denominator))
        header.append(len(converted))
        output.append(" ".join(map(str, header)))
        output.extend(" ".join(map(str, pt)) for pt in converted)
    data = ("\n".join(output)+"\n").encode()
    (workspace/"generators.in").write_bytes(data)
    return dict(source_sha256=sha256(raw).hexdigest(),distinct_triples=len(triples),charts=len(charts),
        native_input_sha256=sha256(data).hexdigest(),counts=counts,new_generator_count_distribution=distribution,
        extra_four_column_rows=four, extra_five_column_rows=five)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("seeds", type=Path)
    ap.add_argument("workspace", type=Path)
    ap.add_argument("--hits", type=Path)
    args = ap.parse_args()
    args.workspace.mkdir(parents=True, exist_ok=True)
    raw, charts, triples = prepare(args.seeds, args.workspace)
    if args.hits:
        receipt = generators(raw, charts, triples, args.hits, args.workspace)
        (args.workspace/"generator-receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")
        print(receipt["counts"],len(receipt["extra_four_column_rows"]),len(receipt["extra_five_column_rows"]))
