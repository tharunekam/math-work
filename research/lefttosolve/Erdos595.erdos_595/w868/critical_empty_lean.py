"""Emit exact Lean UNSAT proofs for the six DIMACS files with an empty input clause."""
import argparse
import hashlib
import json
from pathlib import Path


def write_part(out, name, rows):
    chunks = []
    for index in range(0, len(rows), 64):
        group = f'{name}_{index // 64}'
        chunks.append(group)
        body = ',\n  '.join('[' + ','.join(map(str, row)) + ']' for row in rows[index:index + 64])
        out.write(f'private def {group} : Array (List Int) := #[\n  {body}]\n')
    expression = ' ++ '.join(chunks) or '#[]'
    return f'(decode ({expression}))'


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('dimacs', type=Path)
    args.add_argument('out', type=Path)
    opts = args.parse_args()
    cases = json.loads(Path(__file__).with_name('critical-lower-sat.json').read_text())['cases']
    with opts.out.open('w') as out:
        out.write('''prelude
import Std.Sat.CNF.Basic

namespace W868.CriticalEmptyCases
open Std.Sat

private def decode (rows : Array (List Int)) : CNF Nat :=
  ⟨rows.map (fun row => row.map (fun lit => (lit.natAbs - 1, decide (0 < lit))))⟩

private theorem empty_between (before after : CNF Nat) :
    (before.add [] ++ after).Unsat := by
  intro a
  simp only [CNF.eval_append, CNF.eval_add, CNF.Clause.eval_nil, Bool.false_and]

''')
        found = []
        for name, case in cases.items():
            path = opts.dimacs / (name + '.cnf')
            data = path.read_bytes()
            if hashlib.sha256(data).hexdigest() != case['cnf_sha256']:
                raise ValueError(f'DIMACS digest mismatch for {name}')
            rows = [list(map(int, row.split())) for row in data.decode().splitlines()
                    if row and row[0] not in 'cp']
            if len(rows) != case['clauses'] or any(row[-1] != 0 or 0 in row[:-1] for row in rows):
                raise ValueError(f'invalid DIMACS clause list in {name}')
            rows = [row[:-1] for row in rows]
            if [] not in rows:
                continue
            i = rows.index([])
            ident = name.replace('-', '_')
            out.write(f'/- {name}; DIMACS SHA-256 {case["cnf_sha256"]}. '
                      f'Clause {i + 1} is empty. -/\n')
            prefix = write_part(out, ident + '_before', rows[:i])
            suffix = write_part(out, ident + '_after', rows[i+1:])
            out.write(f'def {ident} : CNF Nat := {prefix}.add [] ++ {suffix}\n'
                      f'theorem {ident}_unsat : {ident}.Unsat := empty_between _ _\n\n')
            found.append(ident)
        if len(found) != 6:
            raise ValueError(f'Expected six formulas with an empty clause, found {len(found)}')
        out.write('end W868.CriticalEmptyCases\n\n')
        for ident in found:
            out.write(f'#print axioms W868.CriticalEmptyCases.{ident}_unsat\n')


if __name__ == '__main__':
    main()
