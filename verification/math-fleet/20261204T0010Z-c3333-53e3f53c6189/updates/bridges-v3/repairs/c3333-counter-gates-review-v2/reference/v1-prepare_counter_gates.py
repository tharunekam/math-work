#!/usr/bin/env python3
"""Prepare exact CounterCNF gate lemmas without a solver or Lean invocation."""
import ast
from datetime import datetime, timezone
import hashlib
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'a214294-review/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/strategy/signed_model.py'
OUT = ROOT / 'c3333-counter-gates-review'


def meta(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


def formula(name, size, clauses):
    rows = []
    for clause in clauses:
        rows.append('    [' + ', '.join(f'({abs(lit)-1}, {str(lit > 0).lower()})' for lit in clause) + ']')
    return f'def {name} : CNF (Fin {size}) :=\n  ⟨#[\n' + ',\n'.join(rows) + '\n  ]⟩\n'


def main():
    if OUT.exists():
        raise SystemExit('Refusing to overwrite the isolated gate packet')
    OUT.mkdir()
    text = SOURCE.read_text()
    node = next(n for n in ast.parse(text).body if isinstance(n, ast.ClassDef) and n.name == 'CounterCNF')
    namespace = {'product': product}
    exec(compile(ast.Module(body=[node], type_ignores=[]), '<pinned-counter-class>', 'exec'), namespace)
    CounterCNF = namespace['CounterCNF']
    half, full = [], []
    assert CounterCNF(2, half).half_adder(1, 2) == (3, 4)
    assert CounterCNF(3, full).full_adder(1, 2, 3) == (4, 5)
    records = []
    for name, clauses, arity in [('half', half, 2), ('full', full, 3)]:
        rows = []
        for values in product((False, True), repeat=arity+2):
            actual = all(any(values[abs(lit)-1] == (lit > 0) for lit in clause) for clause in clauses)
            total = sum(values[:arity])
            expected = values[arity] == bool(total % 2) and values[arity+1] == (total >= 2)
            assert actual == expected
            if actual:
                assert total == int(values[arity]) + 2 * int(values[arity+1])
            rows.append({'values': list(values), 'cnf_satisfied': actual, 'arithmetic_relation': expected})
        records.append({'gate': name, 'clauses': clauses, 'truth_table': rows})
    lean = '''import Encoding35

/-!
Exact half-adder and full-adder clause schemas from the pinned CounterCNF.
The finite checks below are ordinary kernel `decide`, never `native_decide`.

This file proves only the primitive gate schemas and their arithmetic value.
Their use in a particular signed/duplicated-literal network, the weighted
reduction loop, auxiliary numbering, exact-sum units and geometric balances
remain separate obligations. This source has not been compiled by Lean.
-/

open Std.Sat

namespace Packing35.CounterGatesReview

def bit (value : Bool) : ℕ := if value then 1 else 0

'''
    lean += formula('halfFormula', 4, half) + '\n'
    lean += formula('fullFormula', 5, full) + '\n'
    lean += '''/-- The seven actual half-adder clauses characterize sum and carry. -/
theorem half_formula_iff (a b s carry : Bool) :
    halfFormula.eval ![a, b, s, carry] = true ↔
      s = Bool.xor a b ∧ carry = (a && b) := by
  cases a <;> cases b <;> cases s <;> cases carry <;> decide

/-- The fourteen actual full-adder clauses characterize parity and majority. -/
theorem full_formula_iff (a b c s carry : Bool) :
    fullFormula.eval ![a, b, c, s, carry] = true ↔
      s = Bool.xor (Bool.xor a b) c ∧
      carry = ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> cases s <;> cases carry <;> decide

theorem half_addition (a b s carry : Bool)
    (satisfied : halfFormula.eval ![a, b, s, carry] = true) :
    bit a + bit b = bit s + 2 * bit carry := by
  have relation := (half_formula_iff a b s carry).mp satisfied
  cases a <;> cases b <;> cases s <;> cases carry <;> simp_all [bit]

theorem full_addition (a b c s carry : Bool)
    (satisfied : fullFormula.eval ![a, b, c, s, carry] = true) :
    bit a + bit b + bit c = bit s + 2 * bit carry := by
  have relation := (full_formula_iff a b c s carry).mp satisfied
  cases a <;> cases b <;> cases c <;> cases s <;> cases carry <;> simp_all [bit]

/-- Every two input bits have a satisfying, arithmetically correct extension. -/
theorem half_extension (a b : Bool) :
    ∃ s carry : Bool, halfFormula.eval ![a, b, s, carry] = true ∧
      bit a + bit b = bit s + 2 * bit carry := by
  have sat := (half_formula_iff a b (Bool.xor a b) (a && b)).mpr ⟨rfl, rfl⟩
  exact ⟨Bool.xor a b, a && b, sat, half_addition a b _ _ sat⟩

/-- Every three input bits have a satisfying, arithmetically correct extension. -/
theorem full_extension (a b c : Bool) :
    ∃ s carry : Bool, fullFormula.eval ![a, b, c, s, carry] = true ∧
      bit a + bit b + bit c = bit s + 2 * bit carry := by
  let sum := Bool.xor (Bool.xor a b) c
  let carry := (a && b) || (a && c) || (b && c)
  have sat := (full_formula_iff a b c sum carry).mpr ⟨rfl, rfl⟩
  exact ⟨sum, carry, sat, full_addition a b c _ _ sat⟩

#print axioms half_formula_iff
#print axioms full_formula_iff
#print axioms half_addition
#print axioms full_addition
#print axioms half_extension
#print axioms full_extension

end Packing35.CounterGatesReview
'''
    (OUT/'CounterGates35Review.lean').write_text(lean)
    (OUT/'counter-class-source.py').write_text(ast.get_source_segment(text, node) + '\n')
    (OUT/'gate-tables.json').write_text(json.dumps({'gates': records}, indent=2)+'\n')
    provenance = {'created_utc': datetime.now(timezone.utc).isoformat(),
                  'source_commit': 'd29d7f9d190fbd19a99c676c38194ee0cb184cfe',
                  'source_relative_path': str(SOURCE.relative_to(ROOT/'a214294-review')),
                  'source': meta(SOURCE),
                  'class_source': meta(OUT/'counter-class-source.py'),
                  'lean_source': meta(OUT/'CounterGates35Review.lean'),
                  'half_clauses': len(half), 'full_clauses': len(full),
                  'truth_assignments_checked': 48,
                  'python_schema_check_passed': True,
                  'lean_executed': False, 'kernel_checked': False,
                  'official_checked': False, 'full_target_accepted': False,
                  'solver_invocations': 0}
    (OUT/'source-provenance.json').write_text(json.dumps(provenance, indent=2)+'\n')
    (OUT/'README.md').write_text('''# Exact C3333 counter gate schemas

The actual `CounterCNF` class in the pinned C3333 source emits seven half-adder
clauses and fourteen full-adder clauses. This packet preserves those exact
schemas and all 48 truth assignments, independently checking both Boolean
equivalence and the integer identity `inputs = sum + 2 * carry`.

`CounterGates35Review.lean` contains six complete source proofs for actual
`Std.Sat.CNF` formulas: characterization, arithmetic soundness, and satisfying
extension for each gate. All Lean source is **uncompiled**. The finite Python
result is not a kernel acceptance or a full-target verdict.

Only the reviewed class AST is executed to emit the two primitive schemas;
the full module is not imported and no SAT solver is invoked. The preparation
script is preserved. Input identity is bound to the original worker commit.

The concrete counter network still needs signed and repeated input-literal
interpretation, weighted-reduction and auxiliary-variable mapping, output
units, and the physical area/signed-balance hypotheses. These six lemmas are
a small component of that bridge, not a proof of the entire counter or A214294.
The frozen ten-module hosted request is unchanged.
''')
    (OUT/'prepare_counter_gates.py').write_bytes(Path(__file__).read_bytes())
    files = [{'path': str(p.relative_to(OUT)), **meta(p)} for p in sorted(OUT.iterdir()) if p.is_file()]
    (OUT/'MANIFEST.json').write_text(json.dumps({'files':files,'self_excluded':'MANIFEST.json'},indent=2)+'\n')
    print(json.dumps(provenance, indent=2))


if __name__ == '__main__':
    main()
