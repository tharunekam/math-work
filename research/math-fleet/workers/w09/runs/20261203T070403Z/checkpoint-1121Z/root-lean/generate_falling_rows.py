"""Exact endpoint certificates through the proved short-factorial normalization.

This produces ordinary tactic proofs only. The generator does not supply an
axiom or evaluator; each inequality is reduced and verified by Lean's kernel.
"""
from pathlib import Path

here=Path(__file__).resolve().parent
for n in range(6,40):
    r=2*n-2
    text=f'''import ThreeData
import ThreeFallingNumbers
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData

theorem falling_{n} : ThreeFalling.check {n} (denominator {n}) (weights {n}) = true := by
  apply ThreeFalling.check_of_rows
  intro k hk
  have hk' : k ≤ {r} := by simpa [ThreeCertificate.degree] using hk
  interval_cases k <;> decide +kernel

#print axioms falling_{n}
end MO121687.ThreeData
'''
    (here/f'ThreeFallingRows{n}.lean').write_text(text)
print('Generated 34 exact endpoint certificate files; not yet kernel checked.')
