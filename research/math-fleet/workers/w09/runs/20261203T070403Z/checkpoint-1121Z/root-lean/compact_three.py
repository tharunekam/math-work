"""Produce ordinary tactic-only compact endpoint proofs, without metaprograms.

Each branch still invokes Lean's kernel on one numerical coefficient row.
Dimension5 is left untouched while its original pilot check is in flight.
"""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
dimensions = [int(x) for x in sys.argv[1:]] or list(range(6,40))
for n in dimensions:
    r=2*n-2
    text=f'''import ThreeData
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open ThreeCertificate

theorem check_{n} : check {n} (denominator {n}) (weights {n}) = true := by
  apply check_of_rows
  intro k hk
  have hk' : k ≤ {r} := by simpa [degree] using hk
  interval_cases k <;> decide +kernel

#print axioms check_{n}
end MO121687.ThreeData
'''
    p=here/f'ThreeRows{n}.lean'
    if not p.exists() or p.read_text()!=text:
        p.write_text(text)
    rep=f'''import ThreeData
import EndpointRepresentation
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace MO121687.ThreeData
open Finset

theorem representation_{n} : Full.checkRepresentation {n} (denominator {n}) (weights {n}) = true := by
  apply decide_eq_true_iff.mpr
  refine ⟨by decide +kernel, ?_, ?_⟩
  · decide +kernel
  · intro i hi j hj
    have hi' : i ≤ 4 := by have := mem_range.mp hi; omega
    have hj' : j ≤ 4 := by have := mem_range.mp hj; omega
    interval_cases i <;> interval_cases j <;> decide +kernel

#print axioms representation_{n}
end MO121687.ThreeData
'''
    p=here/f'ThreeRepresentation{n}.lean'
    if not p.exists() or p.read_text()!=rep:
        p.write_text(rep)
    print(n,len(text.encode()),len(rep.encode()))
