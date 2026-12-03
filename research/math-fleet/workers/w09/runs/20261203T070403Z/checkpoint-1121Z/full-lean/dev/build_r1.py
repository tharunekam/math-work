"""Vendor the attributed R1 argument against the exact supplied theorem type."""
import json
from pathlib import Path
own = Path(__file__).resolve().parent.parent
workspace = own.parent.parent
reduction = (workspace/'intake/mo-121687.R1.lean').read_text()
decl = json.loads((workspace/'intake/mo121687-current.json').read_text())['lean']
exact_type = decl.split('theorem main :', 1)[1].strip()
reduction = reduction.replace('import OMAStatements.S_mo_121687', '''import OriginalReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Tactic.NormNum
/- Imported R1 proofs are from the existing @UlteriorAI reduction, commit
047ae02. The type below is copied from the registered MO 121687 statement. -/''')
needle = 'theorem main : H1 → H2 → type_of% @OMA.S_mo_121687.main := by'
assert needle in reduction
reduction = reduction.replace(needle, 'def RootStatement : Prop :=\n  '+exact_type+'\n\ntheorem main : H1 → H2 → RootStatement := by')
reduction += '''
namespace MO121687.Full

/-- The registered MO 121687 assertion reduced to the finite endpoints and
the baseline-zero arithmetic. No assumptions about the original polynomial
or the rectangular rounding inequality remain. -/
theorem root_from_certificates (four : EndpointFour)
    (small : ∀ n, 5 ≤ n → n < 40 → ZeroCertificates n 2)
    (ends : ∀ n, 4 ≤ n → n < 40 → Endpoint n)
    (large : ∀ n, 40 ≤ n → ZeroCertificates n 0) :
    OMA.R_mo_121687_R1.RootStatement :=
  OMA.R_mo_121687_R1.main h1_original (h2_original four small ends large)

#print axioms root_from_certificates
end MO121687.Full
'''
(own/'R1Reduction.lean').write_text(reduction)
