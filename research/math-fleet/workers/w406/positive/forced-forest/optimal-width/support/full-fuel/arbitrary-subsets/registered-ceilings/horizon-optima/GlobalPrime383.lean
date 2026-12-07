import MathFleet.W406.GlobalHorizonBounds

/-! Exact smallest unrestricted horizon for the level-41 prime-383 row.
At the smallest horizon the least possible cutoff is 524288. W43, W36 and
W114 provided the original search and prices for TheBarLab's recurrence. -/
open Finset
namespace MathFleet.W406.GlobalPrime383
open MathFleet.W114 MathFleet.W406.ForcedForest

private abbrev factors : Finset ℕ := {13,43,47,61,127,151,383}
private abbrev scale : ℕ := 70368744177664
private abbrev flat (_ : ℕ) : ℚ := 2/3831

theorem attainable : Bounds 383 0 scale factors 524288 3832 23 flat (2/3831) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ?_, ?_, ?_, ?_, by decide +kernel⟩
  · intro f _
    exact le_rfl
  · intro k
    exact mersenneBelow27 ⟨k.val,by have h := k.isLt; omega⟩
  · intro j U _
    dsimp only
    intro _ low high congruence
    change 384 ≤ candidate 1 j.val U at low
    change candidate 1 j.val U ≤ 524287 at high
    rw [Nat.mod_eq_of_lt (by omega : candidate 1 j.val U < 2097152)] at congruence
    omega
  · intro k j U _
    dsimp only
    intro _ low high
    omega

theorem horizon_minimal {z h e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 383 0 scale factors z h e cost rate) : 3832 ≤ h := by
  by_contra! small
  have base := smallHorizonBudget row (by omega)
  have floors := sumFloor row (show h ≤ 3831 by omega)
  have tail := tail_nonnegative row
  norm_num [factors,scale,Finset.sum_insert,Finset.prod_insert] at floors base
  linarith only [base,floors,tail]

theorem exponent_minimal {z e' : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 383 0 scale factors z 3832 e' cost rate) : 23 ≤ e' := by
  by_contra! small
  have base := smallHorizonBudget row (by decide : 3832 ≤ 2097153)
  have floors := sumFloor row (show 3832 ≤ 3832 from le_rfl)
  have tail := tail_at_least row (show e' ≤ 22 by omega)
  norm_num [factors,scale,Finset.sum_insert,Finset.prod_insert] at floors base tail
  linarith only [base,floors,tail]

theorem cutoff_minimal {z e' : ℕ} {cost : ℕ → ℚ} {rate : ℚ}
    (row : Bounds 383 0 scale factors z 3832 e' cost rate) : 524288 ≤ z := by
  have depth := exponent_minimal row
  obtain ⟨_,_,_,_,_,hm,_,_,_⟩ := row
  have test := hm ⟨19,by omega⟩
  change 524287 < z ∨ ¬Nat.Prime 524287 ∨ 524287 ∈ ({23,137,547}:Finset ℕ) at test
  rcases test with below | composite | excluded
  · omega
  · exact False.elim (composite prime524287)
  · exact False.elim ((by decide : 524287 ∉ ({23,137,547}:Finset ℕ)) excluded)

theorem least_horizon : IsLeast
    {h : ℕ | ∃ z e cost rate, Bounds 383 0 scale factors z h e cost rate} 3832 := by
  refine ⟨⟨524288,23,flat,2/3831,attainable⟩,?_⟩
  rintro y ⟨z,e,cost,rate,row⟩
  exact horizon_minimal row

theorem least_cutoff_at_minimum : IsLeast
    {z : ℕ | ∃ e cost rate, Bounds 383 0 scale factors z 3832 e cost rate} 524288 := by
  refine ⟨⟨23,flat,2/3831,attainable⟩,?_⟩
  rintro y ⟨e,cost,rate,row⟩
  exact cutoff_minimal row

theorem least_exponent_at_minimum : IsLeast
    {e : ℕ | ∃ z cost rate, Bounds 383 0 scale factors z 3832 e cost rate} 23 := by
  refine ⟨⟨524288,flat,2/3831,attainable⟩,?_⟩
  rintro y ⟨z,cost,rate,row⟩
  exact exponent_minimal row

end MathFleet.W406.GlobalPrime383
