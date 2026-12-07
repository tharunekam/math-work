import RamseyTraceExtremizer
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos77TraceProfiles

open Erdos77Binary (Cube)
open Erdos77WeightedTraces

private def binomial : Erdos77Pascal.Triangle where
  entry := Nat.choose
  zero := Nat.choose_zero_right
  diagonal := Nat.choose_self
  next := Nat.choose_succ_succ'
  monotone := fun k _ _ h => Nat.choose_le_choose k h

/-- Every binomial face inequality has equality for the same nonnegative
integer multiplicities. This is a statement about the trace-count model. -/
theorem all_binomial_caps_are_sharp (k m : ℕ) :
    ∃ F : Cube m → ℕ, ∀ T, 1+facePopulation m F T = (k+ones m T).choose (ones m T) :=
  ⟨saturatedTrace binomial k m, saturated_face binomial k m⟩

/-- A positive layer with uniform multiplicity satisfies every face
constraint, with exact total mass and mass on the marked coordinate. -/
theorem uniform_layer (k m s c : ℕ) (hc : c≤k.choose (s+1)) :
    let F := fun U : Cube (m+1) => if ones (m+1) U=s+1 then c else 0
    (∀ T, 1+facePopulation (m+1) F T ≤ (k+ones (m+1) T).choose (ones (m+1) T)) ∧
      weigh 1 1 (m+1) F = c*(m+1).choose (s+1) ∧
      weigh 1 1 m (fun U => F (true,U)) = c*m.choose s := by
  have above : ∀ t, binomial.entry 0 (t+1)=0 :=
    fun t => Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ t)
  exact ⟨single_width_faces binomial k (m+1) (s+1) c (Nat.zero_lt_succ s) hc,
    width_total binomial above (m+1) (s+1) c, marked_width_total binomial above m s c⟩

end Erdos77TraceProfiles

#print axioms Erdos77TraceProfiles.all_binomial_caps_are_sharp
#print axioms Erdos77TraceProfiles.uniform_layer
