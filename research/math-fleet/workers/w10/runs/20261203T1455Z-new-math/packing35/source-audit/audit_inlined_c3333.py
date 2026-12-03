"""Independent, solver-free audit of the complete C3333 CNF assembly."""
from datetime import datetime, timezone
from hashlib import sha256
from pathlib import Path
import json
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'strategy'))
import inlined_c3333 as subject


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def footprint(tile):
    r, c, a, b = tile
    return frozenset([(r + a, c + k) for k in range(3)] +
                     [(r + k, c + b) for k in range(3)])


def main():
    model = subject.build()  # Pure construction; never instantiates a solver.
    manifest = model['manifest']
    prepared_path = ROOT / 'strategy/inlined-c3333-results/input.json'
    controls_path = ROOT / 'strategy/inlined-c3333-results/controls.json'
    prepared = json.loads(prepared_path.read_text())
    controls = json.loads(controls_path.read_text())
    assert manifest['source_sha256'] == '8b800c6af56daf74dc4b519190e5a2a87c405dfbda0b20934985acf07a2406f3'
    assert manifest['input_sha256'] == prepared['input_sha256'] == digest(prepared['input'])
    assert manifest['input_sha256'] == '83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a'
    assert prepared['controls_sha256'] == digest(controls_path)
    assert controls['source_sha256'] == manifest['source_sha256']
    assert controls['input_sha256'] == manifest['input_sha256']
    assert controls['status'] == 'PASS'
    assert len(controls['positive_controls']) == 4
    assert all(r['status'] == 'SAT' and r['inverse_assignment_verified'] and
               r['remapped_exact_cover_verified'] and r['source_geometry_verified']
               for r in controls['positive_controls'])
    base = model['base']
    assert model['clauses'][:len(base['clauses'])] == base['clauses']
    cursor = len(base['clauses'])
    private_sets, shared_sets = [], []
    checked = 0
    for q, (part, original) in enumerate(zip(model['parts'], model['source_parts'])):
        lo, hi = 11259 + 1846 * q, 13104 + 1846 * q
        private = set(range(lo, hi + 1))
        shared = set(original['interface_ids']) | set(original['pattern_by_flag'])
        assert len(shared) == 910
        assert [part['first_private'], part['last_private']] == [lo, hi]
        assert all(private.isdisjoint(previous) for previous in private_sets)
        assert all(v <= 11258 for v in shared)
        private_sets.append(private)
        shared_sets.append(shared)
        renamed = model['clauses'][cursor:cursor + len(original['clauses'])]
        assert renamed == part['clauses']
        cursor += len(renamed)
        for source_clause, target_clause in zip(original['clauses'], renamed):
            expected = []
            for literal in source_clause:
                var = abs(literal)
                assert var in shared or 11259 <= var <= 13104
                result = var if var <= 11258 else var + 1846 * q
                expected.append(result if literal > 0 else -result)
                back = result if result <= 11258 else result - 1846 * q
                assert back == var
                checked += 1
            assert target_clause == expected
    assert checked == manifest['checked_literal_roundtrips'] == 470744
    assert cursor == 296256
    all_tiles = list(base['tiles']) + [tuple(t) for p in model['parts'] for t in p['internal_vars'].values()]
    legal = {(r, c, a, b) for r in range(33) for c in range(33)
             for a in (0, 2) for b in (0, 2)}
    assert len(all_tiles) == len(set(all_tiles)) == 4356
    assert set(all_tiles) == legal
    cross = {(17, k) for k in range(35)} | {(k, 17) for k in range(35)}
    assert all(footprint(t) & cross for t in base['tiles'])
    for q, part in enumerate(model['parts']):
        rows = range(18, 35) if q >= 2 else range(17)
        cols = range(18, 35) if q % 2 else range(17)
        quadrant = {(r, c) for r in rows for c in cols}
        assert len(part['internal_vars']) == 900 and len(part['holes']) == 289
        assert set(part['holes']) == quadrant
        assert all(footprint(t) <= quadrant for t in part['internal_vars'].values())
        assert {v for v, t in enumerate(base['tiles'], 1) if footprint(t) & quadrant} == set(model['source_parts'][q]['interface_ids'])
    nw = {r['flag']: frozenset(map(tuple, r['holes'])) for r in base['flags'][0]}
    lookup = {h: f for f, h in nw.items()}
    independent_pairs = []
    for flag, holes in nw.items():
        partner = lookup[frozenset((c, r) for r, c in holes)]
        assert partner != flag
        if flag < partner:
            independent_pairs.append([flag, partner])
    independent_pairs.sort()
    assert len(independent_pairs) == 329
    assert independent_pairs == manifest['normalization']['pattern_pairs']
    assert model['clauses'][-1] == [a for a, b in independent_pairs]
    units = sorted([[-753], [-746], [-573], [-446], [-311], [-184], [-11], [-4]])
    assert manifest['added_unit_clauses'] == units
    assert model['clauses'][-9:-1] == units
    assert len(model['clauses']) == 352737 and model['variables'] == 18642
    receipt = dict(
        status='PASS', checked_at_utc=datetime.now(timezone.utc).isoformat(),
        reviewer='coordination_audit', audit_source_sha256=digest(__file__),
        subject_source_sha256=manifest['source_sha256'],
        cnf_sha256=manifest['input_sha256'], variables=model['variables'],
        clauses=len(model['clauses']), signed_literal_roundtrips=checked,
        private_ranges=[[min(s), max(s)] for s in private_sets],
        physical_placements=4356, independent_transpose_pattern_pairs=329,
        preserved_clause_count=manifest['preserved_clauses'],
        preserved_logs=manifest['preserved_logs'], added_units=units,
        unit_dependency_cnf_sha256=manifest['unit_dependency_cnf_sha256'],
        unit_file_sha256=manifest['unit_file_sha256'],
        input_receipt_sha256=digest(prepared_path), controls_receipt_sha256=digest(controls_path),
        positive_control_receipt_reviewed=True, new_solver_calls=0,
        mathematical_scope='Complete C3333X3 branch; transpose is an existence normalization, not a symmetry assumption on the packing.',
        dependency_scope='The retained cuts and units rely on their previously recorded semantic derivations and independent UNSAT checks. This assembly audit checks pins and mappings, not a new proof-certificate replay.',
        limitations=['The four positive controls concern separate quadrants, not a complete 242-tile board.',
                     'An exploratory UNSAT report still needs a checked certificate and certification of retained derived cuts before it proves the branch.'])
    out = ROOT / 'source-audit/inlined-c3333-review.json'
    out.write_text(json.dumps(receipt, indent=2) + '\n')
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
