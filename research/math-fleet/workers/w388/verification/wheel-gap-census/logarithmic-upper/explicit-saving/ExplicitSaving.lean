import SharpSigned
import ReferenceRational

/-! Closed signed and cutoff logarithmic savings. The analytic stock, reference
coefficient and exact cost are credited to François Brunel's Erdős 687 archive,
with the original OpenAI Jacobsthal sieve; see the attached provenance receipt. -/

namespace W388ExplicitSaving
open Filter
open scoped Asymptotics

theorem signed_157 :
    (fun k : ℕ => (Erdos970.jacobsthalFunction k:ℝ)) =O[atTop]
      (fun k : ℕ => (k:ℝ)^2/(Real.log k)^(157/1000:ℝ)) :=
  W388SharpSigned.signed_upper (by norm_num) (by norm_num) W388ReferenceRational.reference_lower

theorem cutoff_2157 :
    (fun x : ℕ => (Erdos687.Y x:ℝ)) =O[atTop]
      (fun x : ℕ => (x:ℝ)^2/(Real.log x)^(2157/1000:ℝ)) := by
  simpa only [show (2:ℝ)+157/1000=2157/1000 by norm_num] using
    (CoutFerme687.upper (by norm_num) (by norm_num) W388ReferenceRational.reference_lower)

#print axioms signed_157
#print axioms cutoff_2157
end W388ExplicitSaving
