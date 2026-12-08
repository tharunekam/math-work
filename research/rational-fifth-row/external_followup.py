"""Search and close only the newly transposed five-label shapes, with existing shapes deduplicated."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from known_affine_grids import registry
from prime_power_search import factor
from transpose_products import load_solver, stream_divisors
from transpose_search import certificate, find_points, pair, rational_square, task_plan, transpose


def main():
    here = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--solver', type=Path, required=True)
    cli.add_argument('--engine', type=Path, required=True)
    cli.add_argument('--known', type=Path, nargs='+', required=True)
    cli.add_argument('--seeds', type=Path, required=True)
    cli.add_argument('--start', type=int, nargs='+', required=True)
    cli.add_argument('--output', type=Path, required=True)
    opt = cli.parse_args()
    solver = load_solver(opt.solver)
    solver.divisors = stream_divisors
    solver.controls()
    r = registry()
    added = []
    def add(row, source):
        marks, roots, provenance = row
        c0 = roots[0] ** 2
        offsets = [F(z)**2 - c0 for z in marks]
        return r.add(tuple(sorted(roots)), offsets, dict(source=source, provenance=provenance), 1)
    for path in opt.known:
        for i, row in enumerate(json.loads(path.read_text()), 1):
            added.append((path.name, i, add(row, path.name)))
    seeds = json.loads(opt.seeds.read_text())
    for i, row in enumerate(seeds, 1):
        if i not in opt.start:
            added.append((opt.seeds.name, i, add(row, opt.seeds.name)))
    base = len(r.grids)
    for i in opt.start:
        target = add(seeds[i-1], opt.seeds.name)
        assert target >= base
    idx = base
    results = []
    while idx < len(r.grids) and not r.witnesses:
        g = r.grids[idx]
        roots, known = g['roots'], g['known']
        cols = [v*v for v in roots]
        def gap(i, j):
            return factor(abs(roots[i]-roots[j]))+factor(roots[i]+roots[j])
        products, product_stats = solver.scan_table(cols, gap)
        signed, signed_stats = find_points([g],task_plan([g]),opt.engine.resolve(),40)
        assert known <= set(products) and known <= signed[idx]
        hits4, counts = defaultdict(set), Counter()
        for y in sorted(set(products)|signed[idx]):
            if y in known:continue
            hits=tuple(i for i,c in enumerate(cols) if rational_square(c+y))
            counts[len(hits)] += 1
            if len(hits) == 5:
                r.witnesses.append(dict(grid=idx, certificate=certificate(known|{y},cols)))
            if len(hits) == 4:
                hits4[hits].add(y)
        links=[]
        for hits, extras in sorted(hits4.items()):
            for selected in combinations(sorted(known | extras),5):
                rr, kk, forms = transpose(selected,[cols[j] for j in hits])
                source=dict(grid=idx, rows=[pair(y) for y in selected], cols=list(hits), **forms)
                target=r.add(rr,kk,source,2)
                links.append((source,target))
        results.append(dict(grid=idx, roots=roots, known=[pair(y) for y in sorted(known)],
                            origin=g['origins'][0], product_stats=dict(product_stats), signed_stats=signed_stats,
                            union_extra_counts=dict(counts),
                            four_hits=[[n.numerator,n.denominator,h] for h,v in sorted(hits4.items()) for n in sorted(v)],
                            transposes=links))
        print(f'Grid {idx}: {dict(counts)}; {len(links)} transpositions; {len(r.grids)-idx-1} remaining.',flush=True)
        idx+=1
    out=dict(previous_classes=base, input_classes=added, searches=results, witnesses=r.witnesses,
             input_sha256=hashlib.sha256(opt.seeds.read_bytes()).hexdigest())
    opt.output.write_text(json.dumps(out,indent=2)+'\n')
    if r.witnesses:print(json.dumps(r.witnesses),flush=True)
if __name__=='__main__':main()
