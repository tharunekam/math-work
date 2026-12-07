"""Replay the sorted, renumbered LRAT emitted by the Lean formatter."""
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parent.parent / "sat"))
import assemble
from certificate import ORIGINAL, derive


def check():
    source = HERE.parent.parent / "sat/h1-15-fixed-small.res.b64"
    records = assemble.decode_records(source)
    used = sorted({i for ps, _ in records for i in ps if i <= len(ORIGINAL)})
    mapping = {old: new for new, old in enumerate(used, 1)}
    base = [frozenset(ORIGINAL[i - 1]) for i in used]
    db = list(base)
    cnf = [f"p cnf 533 {len(base)}"]
    lrat = []

    def sorted_literals(row):
        return sorted(row, key=lambda z: (abs(z), z < 0))

    def words(row):
        return " ".join(map(str, row))

    for row in base:
        cnf.append(words([*sorted_literals(row), 0]))
    units = 0
    for i, (ps, extras) in enumerate(records, 1):
        parents = [mapping[p] for p in ps]
        row = set(derive(db, parents))
        row.update((-1 if p % 2 else 1) * (p // 2) for p in extras)
        learned = frozenset(row)
        hints = list(reversed(parents))
        false_lits = set(row)
        for j, hint in enumerate(hints):
            unfalsified = db[hint - 1] - false_lits
            if j + 1 == len(hints):
                assert not unfalsified
            else:
                assert len(unfalsified) == 1
                false_lits.add(-next(iter(unfalsified)))
                units += 1
        row_id = len(db) + 1
        mapping[len(ORIGINAL) + i] = row_id
        db.append(learned)
        lrat.append(words([row_id, *sorted_literals(learned), 0, *hints, 0]))
    assert not db[-1]
    out = {"initial_rows": len(base), "learned_rows": len(records), "unit_hints": units,
           "final_empty_id": len(db)}
    for kind, lines in [("cnf", cnf), ("lrat", lrat)]:
        content = "\n".join(lines).encode("ascii")
        out[kind + "_bytes"] = len(content)
        out[kind + "_sha256"] = hashlib.sha256(content).hexdigest()
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    check()
