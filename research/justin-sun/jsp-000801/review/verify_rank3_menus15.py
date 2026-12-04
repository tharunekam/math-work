"""Independent rank-three menu coverage for the sharp fifteen-odd theorem.

This reuses the already audited exact interval primitives, but does not import
producer code or trust producer feasibility tests. Each ordered cone and all
ten-exterior-label choices are reconstructed from the full flat inventory.
"""
from fractions import Fraction
from itertools import combinations
import hashlib
import json
from pathlib import Path
import time

import verify_rank3_menus as core

ROOT = Path(__file__).resolve().parents[1]


def main():
    flatpath = ROOT / 'theory/rank3-flats.json'
    cellpath = ROOT / 'theory/n15/cells3.json'
    flats = json.loads(flatpath.read_text())
    reference = json.loads(cellpath.read_text())
    expected = {entry['flat']: {tuple(c) for c in entry['choices']}
                for entry in reference}
    assert len(expected) == len(reference)
    assert all(len(chosen) == 10 and tuple(sorted(set(chosen))) == chosen
               for choices in expected.values() for chosen in choices)
    assert all(len(entry['choices']) == len(expected[entry['flat']]) for entry in reference)
    results = []
    chambers_checked = 0
    large_active_sets = 0
    candidates_examined = 0
    start = time.monotonic()
    for index, flat in enumerate(flats):
        h, rays = [tuple(v) for v in flat['basis']], [tuple(v) for v in flat['rays']]
        core.verify_cone(h, rays)
        labels = core.menu(rays)
        intervals = [core.admissible_interval(item, rays) for item in labels]
        endpoints = sorted({Fraction(0), Fraction(1)} |
                           {x for interval in intervals if interval for x in interval})
        candidates = set()
        active_sets = set()
        for left, right in zip(endpoints, endpoints[1:]):
            point = (left + right) / 2
            active = tuple(i for i, interval in enumerate(intervals)
                           if interval and interval[0] < point < interval[1])
            chambers_checked += 1
            if len(active) >= 10:
                active_sets.add(active)
        large_active_sets += len(active_sets)
        for active in active_sets:
            if core.rank([row for i in active for row in labels[i]['equations']]) < 3:
                continue
            for chosen in combinations(active, 10):
                candidates_examined += 1
                equations = [row for i in chosen for row in labels[i]['equations']]
                if core.rank(equations) == 3:
                    candidates.add(chosen)
        assert candidates == expected.get(index, set()), {
            'flat': index, 'missing': sorted(expected.get(index, set()) - candidates),
            'extra': sorted(candidates - expected.get(index, set()))}
        if candidates:
            results.append({'flat': index, 'choices': sorted(candidates),
                            'selected_form_keys': [
                                [{'kind': labels[i]['kind'], 'class': labels[i]['class']}
                                 for i in chosen] for chosen in sorted(candidates)]})
    assert len(flats) == 19346 and len(results) == 449
    assert sum(len(r['choices']) for r in results) == 4602
    result = {'target_odd_cardinality': 15, 'required_exterior_labels': 10,
              'flats_checked': len(flats), 'chambers_checked': chambers_checked,
              'large_active_sets': large_active_sets, 'candidates_examined': candidates_examined,
              'qualified_flats': len(results), 'eligible_menus': sum(len(r['choices']) for r in results),
              'every_selected_menu_matches': True, 'seconds': time.monotonic() - start,
              'whole_problem_solved': False,
              'hashes': {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                         for p in [Path(__file__), Path(core.__file__), flatpath, cellpath]},
              'results': results}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
