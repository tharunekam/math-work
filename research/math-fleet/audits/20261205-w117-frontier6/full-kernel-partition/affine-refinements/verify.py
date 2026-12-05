"""Replay all proposed strengthening steps from numbered original clauses and match the target rows."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
INFO = json.loads((HERE / 'claims.json').read_text())

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def rows(path):
    lines = (l.split() for l in path.read_text().splitlines() if l and l[0] not in 'cp')
    result = []
    for line in lines:
        r = list(map(int,line))
        assert r[-1] == 0 and 0 not in r[:-1]
        result.append(tuple(r[:-1]))
    return result

def replay():
    source = ROOT / 'input/inputs/formula.cnf'
    proof = HERE / 'stronger1112.lrat'
    new = HERE / 'stronger1112.cnf'
    final = HERE / 'final5681.cnf'
    old_hash = '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
    assert digest(source) == old_hash
    assert digest(proof) == INFO['positive_hint_proof_sha256']
    assert digest(new) == INFO['derived_refinements_sha256']
    assert digest(final) == INFO['refined_family_sha256']
    db = rows(source)
    assert len(db) == 21602
    original_hints = auxiliary_hints = 0
    for line in proof.read_text().splitlines():
        tokens = list(map(int,line.split()))
        separator = tokens.index(0)
        clause, hints = tuple(tokens[1:separator]), tokens[separator+1:-1]
        assert tokens[-1] == 0 and tokens[0] == len(db)+1 and len(hints) > 0
        known = {-v for v in clause}
        assert all(-v not in known for v in known)
        for i,h in enumerate(hints):
            assert 1 <= h <= len(db)
            row = db[h-1]
            assert not any(v in known for v in row)
            remaining = [v for v in row if -v not in known]
            if i+1 == len(hints):
                assert not remaining
            else:
                assert len(remaining) == 1
                known.add(remaining[0])
            original_hints += h <= 21602
            auxiliary_hints += h > 21602
        db.append(clause)
    assert len(db) == 22773 and db[21661:] == rows(new)
    effective = {frozenset(r) for r in rows(final)}
    assert len(effective) == 5681 and all(frozenset(r) in effective for r in rows(new))
    assert (original_hints,auxiliary_hints) == (22256,62)
    return dict(original_formula_sha256=old_hash, proof_sha256=digest(proof), proof_additions=1171,
                bootstrap=59, source_hints=original_hints, auxiliary_hints=auxiliary_hints,
                stronger_clauses=1112, effective_family=5681)

if __name__ == '__main__':
    print(json.dumps(replay(),indent=2))
