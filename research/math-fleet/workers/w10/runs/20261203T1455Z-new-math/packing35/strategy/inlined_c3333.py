"""Complete C3333X3 model with four disjointly renamed quadrant CNFs.

No search runs on import. Preparation checks literal remappings and four source
positive controls. The bounded run reports UNSAT only as an uncertified result.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, '/tmp/w10-180210011b6a-packing/python-sat')
from pysat.solvers import Solver
import interface_model as interface
import signed_model as geometry
from quadrant_oracle import QuadrantOracle, cnf_hash
from interface_symmetry import SymmetryTransport

ROOT = Path(__file__).resolve().parent
OUT = Path('/tmp/w10-180210011b6a-packing/strategy/inlined-c3333')
SMALL = ROOT / 'inlined-c3333-results'
BASE_SHA = 'b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de'
UNIT_SHA = 'ed7ed6bb2284f7b9d0a4426634695bfe8eafb7241ff8a515e03d989d991cfc2e'


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def save(path, record):
    Path(path).write_text(json.dumps(record, indent=2) + '\n')


def remap_literal(literal, master_max, offset):
    variable = abs(literal)
    target = variable if variable <= master_max else variable + offset
    return target if literal > 0 else -target


def build():
    base = interface.build()
    master_max = base['variables']
    assert master_max == 11258
    assert cnf_hash(master_max, base['clauses']) == BASE_SHA
    # Call the pure builder without instantiating any solver or changing it.
    builder = QuadrantOracle.__new__(QuadrantOracle)
    builder.model = base
    source_parts = [builder._build(q) for q in range(4)]
    clauses = list(base['clauses'])
    number = master_max
    parts = []
    allocated = set(range(1, master_max + 1))
    roundtrip_literals = 0
    clause_offsets = []
    for q, source in enumerate(source_parts):
        original_private = set(range(master_max + 1, source['variables'] + 1))
        seen = {abs(v) for clause in source['clauses'] for v in clause}
        shared = set(source['interface_ids']) | set(source['pattern_by_flag'])
        assert seen - original_private == shared
        assert seen & original_private == original_private
        assert len(original_private) == 1846
        offset = number - master_max
        first = number + 1
        number += len(original_private)
        private_map = dict(zip(sorted(original_private), range(first, number + 1)))
        reverse_map = {v: k for k, v in private_map.items()}
        assert len(reverse_map) == len(original_private)
        assert allocated.isdisjoint(reverse_map)
        allocated.update(reverse_map)
        renamed = [[remap_literal(v, master_max, offset) for v in clause]
                   for clause in source['clauses']]
        # An independently enumerated dictionary checks every formula-produced
        # rename and its inverse, including private holes and selector counters.
        for original_clause, new_clause in zip(source['clauses'], renamed):
            assert len(original_clause) == len(new_clause)
            for original, new in zip(original_clause, new_clause):
                expected = private_map.get(abs(original), abs(original))
                assert abs(new) == expected and (new > 0) == (original > 0)
                assert reverse_map.get(abs(new), abs(new)) == abs(original)
                roundtrip_literals += 1
        clause_offsets.append((len(clauses), len(clauses) + len(renamed)))
        clauses.extend(renamed)
        parts.append(dict(quadrant=q, clauses=renamed, original=source,
                          first_private=first, last_private=number, offset=offset,
                          internal_vars={private_map[v]: t for v, t in source['internal_vars'].items()},
                          holes={p: private_map[v] for p, v in source['holes'].items()},
                          cnf_sha256=cnf_hash(number, renamed)))
    assert number == 18642 and len(clauses) == 296256
    assert allocated == set(range(1, number + 1))
    all_tiles = list(base['tiles']) + [t for part in parts for t in part['internal_vars'].values()]
    assert len(all_tiles) == len(set(all_tiles)) == 4356
    assert set(all_tiles) == set(geometry.baseline.PYRAMIDS)
    for q, part in enumerate(parts):
        assert all(geometry.baseline.cells(t) <= geometry.QUADS[q]
                   for t in part['internal_vars'].values())

    stage2 = json.loads((ROOT / 'lazy-oracle-results/result.json').read_text())
    stage3 = json.loads((ROOT / 'lazy-oracle-v3-results/result.json').read_text())
    assert stage3['preserved_clause_count'] == stage2['added_clauses'] == 25856
    assert stage3['preserved_clause_log_sha256'] == stage2['added_clause_log_sha256']
    previous = []
    log_sources = []
    for stage in (stage2, stage3):
        path = Path(stage['added_clause_log'])
        assert digest(path) == stage['added_clause_log_sha256']
        loaded = [json.loads(line) for line in path.read_text().splitlines()]
        previous.extend(row['clause'] for row in loaded)
        log_sources.append(dict(path=str(path), sha256=digest(path), records=len(loaded)))
    assert len(previous) == stage3['added_clauses'] == 56472
    assert len({tuple(sorted(c)) for c in previous}) == len(previous)
    transform = SymmetryTransport(base)
    assert all(abs(v) in transform.allowed_variables for c in previous for v in c)
    clauses.extend(previous)

    unit_file = ROOT.parent / 'profile-enumeration/backbone-20261203T164334Z/ready-units.jsonl'
    assert digest(unit_file) == UNIT_SHA
    units = [json.loads(line) for line in unit_file.read_text().splitlines()]
    assert {tuple(row['clause']) for row in units} == {(-4,), (-184,)}
    q0 = source_parts[0]
    shapes = {v: geometry.baseline.cells(base['tiles'][v - 1]) for v in q0['interface_ids']}
    collisions = [[-a, -b] for a, b in combinations(q0['interface_ids'], 2)
                  if shapes[a] & shapes[b]]
    assert len(collisions) == 3439
    augmented_hash = cnf_hash(q0['variables'], q0['clauses'] + collisions)
    base_binaries = {tuple(sorted(c)) for c in base['clauses'] if len(c) == 2}
    assert all(tuple(sorted(c)) in base_binaries for c in collisions)
    unit_images = set()
    for row in units:
        assert row['primary_status'] == row['independent_status'] == 'UNSAT'
        assert row['augmented_cnf_sha256'] == augmented_hash
        assert base['tiles'][-row['clause'][0] - 1] == tuple(row['tile'])
        for image in transform.orbit(row['clause']):
            unit_images.add(tuple(image['clause']))
    assert len(unit_images) == 8
    clauses.extend(map(list, sorted(unit_images)))

    # Existence normalization only: transpose the entire packing if necessary.
    # Transposition fixes the NW quadrant and pairs its 658 patterns into 329
    # orbits. It need not fix a packing, and no tile symmetry is assumed.
    nw = {row['flag']: row for row in base['flags'][0]}
    partners = {v: transform.map_variable(v, 'transpose') for v in nw}
    assert set(partners.values()) == set(nw)
    assert all(partners[partners[v]] == v and partners[v] != v for v in nw)
    representatives = sorted(v for v in nw if v < partners[v])
    assert len(representatives) == 329
    clauses.append(representatives)
    normalization = dict(kind='global transpose existence normalization',
                         representative_flags=representatives,
                         pattern_pairs=[[v, partners[v]] for v in representatives],
                         invariant_packing_assumed=False,
                         proof='Every C3333X3 packing or its full-board transpose has a representative NW pattern; all complete physical and regional constraints are preserved.')

    assert max(abs(v) for c in clauses for v in c) == number
    manifest = dict(variables=number, clauses=len(clauses), base_cnf_sha256=BASE_SHA,
                    input_sha256=cnf_hash(number, clauses),
                    base_with_four_quadrants_clauses=296256,
                    preserved_clauses=len(previous), preserved_logs=log_sources,
                    source_parts=[dict(quadrant=q, original_sha256=part['original']['cnf_sha256'],
                        remapped_sha256=part['cnf_sha256'], private_range=[part['first_private'], part['last_private']],
                        clauses=len(part['clauses']), shared_variables=910, private_variables=1846)
                                  for q, part in enumerate(parts)],
                    checked_literal_roundtrips=roundtrip_literals,
                    physical_placement_count=len(all_tiles),
                    unit_file=str(unit_file), unit_file_sha256=UNIT_SHA,
                    unit_dependency_cnf_sha256=augmented_hash,
                    added_unit_clauses=list(map(list, sorted(unit_images))),
                    normalization=normalization,
                    source_sha256=digest(__file__),
                    dependencies={name: digest(ROOT / name) for name in
                        ['interface_model.py', 'quadrant_oracle.py', 'interface_symmetry.py', 'signed_model.py']},
                    scope='Complete C3333X3 branch only, with computationally derived cuts. UNSAT needs a checked certificate before any mathematical conclusion.')
    return dict(base=base, clauses=clauses, variables=number, parts=parts,
                source_parts=source_parts, manifest=manifest)


def positive_controls(model):
    base = model['base']
    footprints = {frozenset(geometry.baseline.cells(t)): t for t in geometry.baseline.PYRAMIDS}
    interface_ids = {t: i for i, t in enumerate(base['tiles'], 1)}
    table = json.loads((geometry.SOURCE / 'local-controls.json').read_text())
    records = []
    for q, index in enumerate((0, 546, 63, 359)):
        codes, source_tiles = table[index]
        assert len(codes) == 3
        flag = next(r['flag'] for r in base['flags'][q] if r['catalog_index'] == index)
        projected = []
        used = set()
        for column, row, dc, dr in source_tiles:
            cells = {(row + k * dr, column) for k in range(3)} | {(row, column + k * dc) for k in range(3)}
            cells = {(34 - r if q >= 2 else r, 34 - c if q % 2 else c) for r, c in cells}
            assert used.isdisjoint(cells)
            used |= cells
            projected.append(footprints[frozenset(cells)])
        expected_holes = {geometry.local(q, code) for code in codes}
        assert geometry.QUADS[q] - used == expected_holes
        true_shared = {interface_ids[t] for t in projected if t in interface_ids}
        part = model['parts'][q]
        source = part['original']
        assumptions = [flag] + [v if v in true_shared else -v for v in source['interface_ids']]
        extra_units = model['manifest']['added_unit_clauses']
        started = time.monotonic()
        with Solver(name='minisat22', bootstrap_with=part['clauses'] + extra_units) as verifier:
            verifier.conf_budget(100000)
            status = verifier.solve_limited(assumptions=assumptions)
            assert status is True, ('remapped positive control failed', q, index, status)
            signed = set(verifier.get_model())
            assert all(any(v in signed for v in c) for c in part['clauses'] + extra_units)
            inverse = {v if v <= 11258 else v - part['offset'] for v in signed if v > 0
                       and (v <= 11258 or part['first_private'] <= v <= part['last_private'])}
            assert all(any((v > 0) == (abs(v) in inverse) for v in c) for c in source['clauses'])
            holes = {p for p, v in part['holes'].items() if v in signed}
            assert holes == expected_holes
            internal = [t for v, t in part['internal_vars'].items() if v in signed]
            inside_used = set()
            for tile in [base['tiles'][v - 1] for v in true_shared] + internal:
                points = geometry.baseline.cells(tile) & geometry.QUADS[q]
                assert inside_used.isdisjoint(points)
                inside_used |= points
            assert inside_used == geometry.QUADS[q] - holes
        records.append(dict(quadrant=q, source_catalog_index=index, status='SAT',
                            source_geometry_verified=True, inverse_assignment_verified=True,
                            remapped_exact_cover_verified=True, seconds=time.monotonic() - started))
    return dict(status='PASS', solver='minisat22', positive_controls=records,
                source_sha256=digest(__file__), input_sha256=model['manifest']['input_sha256'],
                whole_board_positive_control_available=False,
                scope='Four separate, reflected source quadrant controls. No full-board packing is inferred.')


def verify_whole(model, assignment):
    signed = set(assignment)
    assert all(any(v in signed for v in c) for c in model['clauses'])
    base = model['base']
    interface_witness = interface.verify(base, 'v ' + ' '.join(map(str, assignment)))
    tiles = [t for v, t in enumerate(base['tiles'], 1) if v in signed]
    for part in model['parts']:
        tiles.extend(t for v, t in part['internal_vars'].items() if v in signed)
    used = set()
    for row, column, arm_row, arm_column in tiles:
        assert 0 <= row <= 32 and 0 <= column <= 32 and arm_row in (0, 2) and arm_column in (0, 2)
        cells = {(row + arm_row, column + k) for k in range(3)} | {(row + k, column + arm_column) for k in range(3)}
        assert len(cells) == 5 and used.isdisjoint(cells)
        assert all(0 <= r < 35 and 0 <= c < 35 for r, c in cells)
        used |= cells
    holes = {(r, c) for r in range(35) for c in range(35)} - used
    assert len(tiles) == 242 and len(used) == 1210 and len(holes) == 15
    assert holes == set(map(tuple, interface_witness['proposed_full_board_holes']))
    for q, part in enumerate(model['parts']):
        assert {p for p, v in part['holes'].items() if v in signed} == holes & geometry.QUADS[q]
    return dict(verified=True, size=35, tile_count=242, hole_count=15,
                source_tiles=tiles, official_tiles=[(r, c, i // 2, j // 2) for r, c, i, j in tiles],
                holes=sorted(holes), all_cnf_clauses_verified=True,
                scope='A complete n=35 packing only; not a proof of the all-n conjecture.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--prepare', action='store_true')
    parser.add_argument('--run', action='store_true')
    parser.add_argument('--seconds', type=int, default=900)
    args = parser.parse_args()
    assert args.prepare != args.run
    OUT.mkdir(parents=True, exist_ok=True)
    SMALL.mkdir(exist_ok=True)
    model = build()
    if args.prepare:
        controls = positive_controls(model)
        save(SMALL / 'controls.json', controls)
        input_path = OUT / 'complete-c3333.cnf'
        with input_path.open('w') as stream:
            stream.write(f"p cnf {model['variables']} {len(model['clauses'])}\n")
            for clause in model['clauses']:
                stream.write(' '.join(map(str, clause)) + ' 0\n')
        assert digest(input_path) == model['manifest']['input_sha256']
        save(SMALL / 'input.json', dict(model['manifest'], input=str(input_path),
             controls_sha256=digest(SMALL / 'controls.json')))
        print(json.dumps(dict(status='PREPARED', variables=model['variables'], clauses=len(model['clauses']),
             input_sha256=model['manifest']['input_sha256'], source_sha256=digest(__file__),
             controls=controls), indent=2), flush=True)
        return
    preparation = json.loads((SMALL / 'input.json').read_text())
    assert preparation['source_sha256'] == digest(__file__)
    assert preparation['input_sha256'] == model['manifest']['input_sha256'] == digest(preparation['input'])
    assert preparation['controls_sha256'] == digest(SMALL / 'controls.json')
    controls = json.loads((SMALL / 'controls.json').read_text())
    assert controls['status'] == 'PASS' and controls['input_sha256'] == preparation['input_sha256']
    started = datetime.now(timezone.utc).isoformat()
    start = time.monotonic()
    deadline = start + args.seconds
    next_report = start
    calls = 0
    status = 'UNKNOWN'
    with Solver(name='cadical300', bootstrap_with=model['clauses'], use_timer=True) as solver:
        solver.configure({'seed': 0})
        while time.monotonic() < deadline:
            solver.conf_budget(10000)
            verdict = solver.solve_limited()
            calls += 1
            if verdict is not None:
                if verdict:
                    witness = verify_whole(model, solver.get_model())
                    save(SMALL / 'verified-full-packing.json', witness)
                    status = 'VERIFIED_242_PACKING'
                else:
                    status = 'UNSAT_REPORTED'
                break
            now = time.monotonic()
            if now >= next_report:
                progress = dict(status='UNKNOWN', elapsed_seconds=now - start,
                                limited_calls=calls, solver_stats=solver.accum_stats(),
                                input_sha256=preparation['input_sha256'])
                save(SMALL / 'progress.json', progress)
                print(json.dumps(progress), flush=True)
                next_report = now + 30
        result = dict(started_utc=started, finished_utc=datetime.now(timezone.utc).isoformat(),
                      seconds_budget=args.seconds, elapsed_seconds=time.monotonic() - start,
                      status=status, limited_calls=calls, solver='cadical300',
                      solver_stats=solver.accum_stats(), input_sha256=preparation['input_sha256'],
                      source_sha256=digest(__file__), controls_sha256=preparation['controls_sha256'],
                      formal_proof_certificate_available=False, scope=preparation['scope'])
    save(SMALL / 'result.json', result)
    print(json.dumps(result, indent=2), flush=True)


if __name__ == '__main__':
    main()
