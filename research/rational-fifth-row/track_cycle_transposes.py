"""Screen incoming four-cycle offsets against the established signed/product transposition closure."""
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


def read(path):
    return json.loads(path.read_bytes())


def save(path, data):
    tmp = path.with_suffix('.partial')
    tmp.write_text(json.dumps(data, indent=2) + '\n')
    tmp.replace(path)


def main():
    here = Path(__file__).resolve().parent
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--campaign', type=Path, nargs='+', required=True)
    cli.add_argument('--solver', type=Path, required=True)
    cli.add_argument('--engine', type=Path, required=True)
    cli.add_argument('--original-products', type=Path, required=True)
    cli.add_argument('--output', type=Path, required=True)
    args = cli.parse_args()
    seeds = read(here / 'seeds.json')
    seed_hash = hashlib.sha256((here / 'seeds.json').read_bytes()).hexdigest()
    r = registry()
    base = len(r.grids)

    # Preserve first-seen coordinates and completed scans across successive campaign updates.
    old = read(args.output) if args.output.exists() else {}
    for g in old.get('fresh_grids', []):
        assert r.add(tuple(g['roots']), [F(*v) for v in g['known']], g['origin'], 2) == g['id']
    scanned = {g['grid']:g for g in old.get('fresh_scans', [])}
    new_scans = 0
    existing_hits = set()
    for doc, field in [(read(here / 'split-result.json'), 'additional_four_or_more'),
                       (read(args.original_products), 'four_column_rows')]:
        for table, n, d, hits in doc[field]:
            existing_hits.add((table, F(n, d), tuple(hits)))

    prior_by_hits = defaultdict(set)
    for table, y, hits in existing_hits:
        prior_by_hits[table, hits].add(y)
    current = defaultdict(set)
    files = []
    direct_witnesses = []
    for file in sorted(f for folder in args.campaign for f in folder.glob('*.json')):
        data = read(file)
        num = data['table']
        assert data['seeds_sha256'] == seed_hash
        aa, bb, _ = seeds[num - 1]
        cols = [v*v for v in bb]
        known = {F(v*v - cols[0]) for v in aa}
        for n, d, hits in data['additional_rows']:
            y = F(n, d)
            assert y not in known and [j for j,c in enumerate(cols) if rational_square(c+y)] == hits
            if len(hits) >= 5:
                direct_witnesses.append(certificate(known | {y}, [cols[j] for j in hits[:5]]))
            else:
                assert len(hits) == 4
                current[num, tuple(hits)].add(y)
        files.append([file.parent.name + '/' + file.name, hashlib.sha256(file.read_bytes()).hexdigest()])
    records = []
    pools = []

    def attach(selected, cols, hits, provenance):
        roots, offsets, transforms = transpose(selected, [cols[j] for j in hits])
        target = r.add(roots, offsets, dict(**provenance, **transforms), 2)
        # Independent check without using the chosen anchor or squaring-scale formula.
        tc = [v*v for v in r.grids[target]['roots']]
        ys = sorted(selected)
        scale = F(tc[-1]-tc[0], ys[-1]-ys[0])
        translate = tc[0]-scale*ys[0]
        assert rational_square(scale) and [scale*y+translate for y in ys] == tc
        assert {scale*cols[i]-translate for i in hits} <= r.grids[target]['known']
        return target

    for (num, hits), extras in sorted(current.items()):
        aa, bb, _ = seeds[num - 1]
        cols = [v*v for v in bb]
        known = {F(v*v-cols[0]) for v in aa}
        for y in sorted(extras):
            source = dict(table=num, y=pair(y), hits=list(hits))
            target = attach(known|{y}, cols, hits, source)
            records.append(dict(**source, target=target, previous_row=(num,y,hits) in existing_hits))
        prior = prior_by_hits[num,hits]
        fresh = extras - prior
        if fresh:
            for ys in combinations(sorted(known|prior|extras),5):
                selected = set(ys)
                if selected & fresh and len(selected-known)>=2:
                    source = dict(table=num, selected=[pair(y) for y in ys], hits=list(hits))
                    pools.append(dict(**source, target=attach(selected, cols, hits, source)))

    solver = None
    idx = base
    while idx < len(r.grids) and not r.witnesses and not direct_witnesses:
        g = r.grids[idx]
        cols = [b*b for b in g['roots']]
        known = g['known']
        if idx not in scanned:
            if solver is None:
                solver = load_solver(args.solver)
                solver.divisors = stream_divisors
                solver.controls()
            roots = g['roots']
            def gap(i,j):
                return factor(abs(roots[i]-roots[j])) + factor(roots[i]+roots[j])
            products, stats = solver.scan_table(cols, gap)
            assert all(len(products[y]) == 5 for y in known)
            points, signed_stats = find_points([g], task_plan([g]), args.engine.resolve(), 40)
            assert set(known) <= points[idx]
            scores = Counter()
            hits4 = []
            for y in sorted(set(products) | points[idx]):
                hits = [i for i,c in enumerate(cols) if rational_square(y+c)]
                if y in known:
                    continue
                scores[len(hits)] += 1
                if len(hits) == 5:
                    r.witnesses.append(dict(grid=idx, certificate=certificate(known|{y}, cols)))
                elif len(hits) == 4:
                    hits4.append([*pair(y), hits])
            scanned[idx] = dict(grid=idx, roots=list(roots), scores=dict(scores),
                                product_stats=dict(stats), signed_stats=signed_stats, extra_four=hits4)
            print(f'New grid {idx} searched; {len(hits4)} additional four-cell offsets.', flush=True)
            new_scans += 1
        scan = scanned[idx]
        assert scan['roots'] == list(g['roots'])
        local = defaultdict(set)
        for n,d,hits in scan['extra_four']:
            local[tuple(hits)].add(F(n,d))
        for hits, extras in sorted(local.items()):
            for ys in combinations(sorted(known|extras),5):
                if set(ys) & extras:
                    attach(set(ys), cols, hits, dict(grid=idx, selected=[pair(y) for y in ys], hits=list(hits)))
        idx += 1

    fresh_grids = [dict(id=g['id'], roots=g['roots'], known=[pair(x) for x in sorted(g['known'])],
                        origin=g['origins'][0]) for g in r.grids[base:]]
    report = dict(baseline_shapes=base, files=files, campaign_four_rows=records,
                  pooled_origins=pools, fresh_grids=fresh_grids,
                  fresh_scans=[scanned[i] for i in sorted(scanned)],
                  witnesses=direct_witnesses+r.witnesses)
    save(args.output, report)
    print(f'{len(files)} receipts, {len(records)} four-cell rows, '
          f'{sum(not x["previous_row"] for x in records)} new offsets, '
          f'{len(fresh_grids)} new affine shapes, {new_scans} new searches, '
          f'{len(report["witnesses"])} full witnesses.', flush=True)
    if report['witnesses']:
        print(json.dumps(report['witnesses']), flush=True)


if __name__ == '__main__':
    main()
