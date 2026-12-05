module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace A154258.ResidualRank

/-- The integer factor-bucket dominance criterion. -/
theorem dominant_factor (d e B : ℕ) (he : e ≤ B)
    (hr : B * B < d * e) : e < d := by
  by_contra h
  have hde : d ≤ e := le_of_not_gt h
  exact (not_lt_of_ge (Nat.mul_le_mul (le_trans hde he) he)) hr

/-- A nonnegative finite matrix with strictly dominant rows has no
nontrivial linear relation among its rows. This is the abstract
log-valuation bucket argument of INDEPENDENT.md. -/
theorem no_row_relation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, (∑ j, M i j) < 2 * M i i)
    (c : ι → ℝ) (hc : ∀ j, (∑ i, c i * M i j) = 0) :
    ∀ i, c i = 0 := by
  classical
  have hcol (j : ι) : 2 * (|c j| * M j j) ≤ ∑ i, |c i| * M i j := by
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun i => c i * M i j) (Finset.mem_univ j)
    have hneg : c j * M j j =
        -(∑ i ∈ Finset.univ.erase j, c i * M i j) := by
      rw [hc j] at hsplit
      linarith
    have hbound : |c j| * M j j ≤ ∑ i ∈ Finset.univ.erase j, |c i| * M i j := by
      calc
        |c j| * M j j = |c j * M j j| := by
          rw [abs_mul, abs_of_nonneg (hM j j)]
        _ = |∑ i ∈ Finset.univ.erase j, c i * M i j| := by
          rw [hneg, abs_neg]
        _ ≤ ∑ i ∈ Finset.univ.erase j, |c i * M i j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [abs_mul, abs_of_nonneg (hM i j)]
    have hsplit' := Finset.sum_erase_add (Finset.univ : Finset ι)
      (fun i => |c i| * M i j) (Finset.mem_univ j)
    linarith
  have htotal : (∑ i, 2 * (|c i| * M i i)) ≤ ∑ i, ∑ j, |c i| * M i j := by
    calc
      _ ≤ ∑ j, ∑ i, |c i| * M i j := Finset.sum_le_sum (fun j _ => hcol j)
      _ = _ := Finset.sum_comm
  intro k
  by_contra hk
  have hle (i : ι) : (∑ j, |c i| * M i j) ≤ 2 * (|c i| * M i i) := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ |c i| * (2 * M i i) :=
        mul_le_mul_of_nonneg_left (le_of_lt (hrow i)) (abs_nonneg _)
      _ = _ := by ring
  have hlt : (∑ j, |c k| * M k j) < 2 * (|c k| * M k k) := by
    rw [← Finset.mul_sum]
    calc
      _ < |c k| * (2 * M k k) := mul_lt_mul_of_pos_left (hrow k) (abs_pos.mpr hk)
      _ = _ := by ring
  exact (not_lt_of_ge htotal) (Finset.sum_lt_sum (fun i _ => hle i)
    ⟨k, Finset.mem_univ k, hlt⟩)

end A154258.ResidualRank

#print axioms A154258.ResidualRank.dominant_factor
#print axioms A154258.ResidualRank.no_row_relation
