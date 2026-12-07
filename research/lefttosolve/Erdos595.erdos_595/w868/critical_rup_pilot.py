"""Bind the pilot's seven-clause proof to all 670 clauses in the manifest CNF.

Usage: python critical_rup_pilot.py CASE.cnf critical-lower-sat.json CriticalRUPCore.lean OUTPUT.lean
The generated, standalone OUTPUT has no dependency on a local module name.
The original LRAT additions 812, 813, 817, and 820 form the pilot core.
The parent manifest supplies the independently verified DIMACS digest.
"""
import argparse
import hashlib
import json
from pathlib import Path

CASE = 'n11-1x1-1x1-2x1-6x1'
INPUTS = {
    572: [14], 538: [11], 403: [-11, -14, -22],
    540: [12], 404: [-12, -14, -29], 377: [22, 244], 379: [29, -244],
}


def read_cnf(path, manifest):
    data = path.read_bytes()
    entry = json.loads(manifest.read_text())['cases'][CASE]
    if hashlib.sha256(data).hexdigest() != entry['cnf_sha256']:
        raise ValueError('Input digest differs from the independently checked registry')
    clauses = []
    for line in data.decode('ascii').splitlines():
        if not line.strip() or line.startswith(('c', 'p')):
            continue
        values = list(map(int, line.split()))
        if not values or values[-1] != 0 or 0 in values[:-1]:
            raise ValueError('Invalid DIMACS clause')
        clauses.append(values[:-1])
    if len(clauses) != entry['clauses'] or len(clauses) != 670:
        raise ValueError('Wrong clause count')
    if any(clauses[n - 1] != xs for n, xs in INPUTS.items()):
        raise ValueError('Pilot core differs from the actual indexed input clauses')
    return clauses, entry['cnf_sha256']


def render(xs):
    return '[' + ', '.join(f'({abs(x)-1}, {str(x > 0).lower()})' for x in xs) + ']'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('cnf', 'manifest', 'core', 'output'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    clauses, digest = read_cnf(args.cnf, args.manifest)
    text = [args.core.read_text().rstrip(), '', 'namespace W868.CriticalRUP.Pilot', '',
            'open Std.Sat', '', f'/- {CASE}. DIMACS SHA-256 {digest}. -/']
    names = []
    for start in range(0, len(clauses), 64):
        name = f'clauses{start // 64}'
        names.append(name)
        body = ',\n  '.join(render(c) for c in clauses[start:start + 64])
        text.extend([f'def {name} : Array (CNF.Clause Nat) := #[\n  {body}]', ''])
    text.extend(['def formula : CNF Nat := ⟨' + ' ++ '.join(names) + '⟩', '',
                 'set_option maxRecDepth 32768 in', 'set_option maxHeartbeats 4000000 in',
                 'theorem formula_unsat : formula.Unsat := by',
                 '  have mem (i : Nat) (hi : i < formula.clauses.size) :',
                 '      formula.clauses[i] ∈ formula.clauses := Array.getElem_mem hi',
                 '  exact W868.CriticalRUP.pilot_core formula'])
    for i in INPUTS:
        text.append(f'    (mem {i - 1} (by decide))')
    text.extend(['', 'end W868.CriticalRUP.Pilot', '',
                 '#print axioms W868.CriticalRUP.Pilot.formula_unsat', ''])
    args.output.write_text('\n'.join(text))


if __name__ == '__main__':
    main()
