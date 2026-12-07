prelude
import OMAReductions.R_Rule30_centerColumn_frequency_half_R1
import RingSignedPrefix

open scoped BigOperators
namespace Rule30FirstWrap

/-- A finite-ring cancellation criterion for the registered integer prefix estimate. -/
def RingCancellation : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |2 * signedSum errorTerm N - signedSum (fun t=>sign (diagonal t)) N| ≤ (N : ℤ)

private theorem sum_eq_partial (f:Nat→Int) (N:Nat) :
    (∑ t ∈ Finset.range N, f t) = signedSum f N := by
  induction N with
  | zero=>simp [signedSum]
  | succ N ih=>rw [Finset.sum_range_succ,signedSum,ih]

/-- The genuine registered statement follows from the finite criterion once
the orbit equals the canonical singleton trace. -/
theorem registered_iff_of_observer (x:Nat→Int→Bool) (ux:Rule30PairSeparation.RuleLaw x)
    (seed:∀z:Int,x 0 z=decide (z=0)) (observe:∀t:Nat,Rule30.centerColumn t=x t 0) :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔ RingCancellation := by
  have exact_ (N:Nat) :
      (∑ t ∈ Finset.range N, if Rule30.centerColumn t then (1:ℤ) else -1) =
        2*signedSum errorTerm N-signedSum (fun t=>sign (diagonal t)) N := by
    calc
      _ = signedSum (fun t=>sign (x t 0)) N := by
        simpa only [observe,sign] using sum_eq_partial (fun t=>sign (x t 0)) N
      _ = _ := signed_prefix x ux seed N
  simp only [OMA.R_Rule30_centerColumn_frequency_half_R1.H2,RingCancellation,exact_]

/-- Exact equivalence with the registered canonical single-black seed. -/
theorem registered_iff :
    OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔ RingCancellation :=
  registered_iff_of_observer Rule30.state (fun _ _=>rfl) (fun _=>rfl) (fun _=>rfl)

end Rule30FirstWrap
#print axioms Rule30FirstWrap.registered_iff_of_observer
#print axioms Rule30FirstWrap.registered_iff
