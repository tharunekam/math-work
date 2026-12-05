import FormalConjectures.Other.Rule30
import LogRun

/-! Quantitative restrictions on constant-color center runs of the canonical Rule 30 orbit. -/
namespace Rule30

/-- The deficit from starting age is logarithmically large for either constant color. -/
theorem centerColumn_logarithmic_run (a s n : Nat) (b : Bool) (hs : 0<s)
    (age : 2^(2*s+7)≤a) (run : ∀t<n, centerColumn (a+t)=b) : n≤a-5*s :=
  Rule30AdaptiveRun.logarithmic_run_bound state (fun _ => rfl) (fun _ _ => rfl) a s n b hs age run

/-- Every requested additive saving eventually applies to all constant-color runs. -/
theorem centerColumn_unbounded_run_deficit (K : Nat) :
    ∃A, ∀a, A≤a → ∀n b, (∀t<n, centerColumn (a+t)=b) → n≤a-K :=
  Rule30AdaptiveRun.unbounded_deficit state (fun _ => rfl) (fun _ _ => rfl) K

end Rule30
#print axioms Rule30.centerColumn_logarithmic_run
#print axioms Rule30.centerColumn_unbounded_run_deficit
