import BlockIteration
import BlockRounding

/-! A canonical covering bound from a disjoint block family with controlled relative loss. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem reciprocal_unit_interval (p : ℕ) : 0 ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 := by
  cases p with
  | zero => norm_num
  | succ p =>
    have h : (1 : ℝ) ≤ (p+1 : ℕ) := by exact_mod_cast Nat.succ_pos p
    constructor
    · positivity
    · simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h

theorem block_model_sum (F : Finset (Finset ℕ)) :
    familySum F (fun p : ℕ => (p : ℝ)⁻¹) =
      ∑ T ∈ F, (-1 : ℝ)^T.card * subsetWeight T := by
  unfold familySum
  apply sum_congr rfl
  intro T _hT
  calc
    _ = ∏ p ∈ T, (-1 : ℝ) * (p : ℝ)⁻¹ := by simp
    _ = (∏ _p ∈ T, (-1 : ℝ)) * ∏ p ∈ T, (p : ℝ)⁻¹ := Finset.prod_mul_distrib
    _ = _ := by simp only [Finset.prod_const, subsetWeight]

theorem hit_indicator_product {x : ℕ} (a : ℕ → ℕ) (n : ℕ) :
    (∏ p ∈ primesLE x, (1 - (if p ∈ hitSet x a n then 1 else 0 : ℝ))) =
      if (hitSet x a n).Nonempty then 0 else 1 := by
  classical
  by_cases nonempty : (hitSet x a n).Nonempty
  · rw [if_pos nonempty]
    obtain ⟨p, hp⟩ := nonempty
    have inside := (mem_filter.mp hp).1
    exact Finset.prod_eq_zero inside (by rw [if_pos hp, sub_self])
  · have empty : hitSet x a n = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    simp [empty]

/-- Every finite block decomposition satisfying the displayed elementary
inequalities bounds the original Jacobsthal covering length, for arbitrary residues. -/
theorem Y_lt_of_block_fraction {x H D : ℕ} (C : ℕ) (hC : 0 < C) (hx : 1 ≤ x) (p m : ℕ)
    (Q : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (separate : ∀ j < m, Disjoint (accumulated p Q k j).carrier (Q j))
    (carrier : (accumulated p Q k m).carrier = primesLE x)
    (moduli : ∀ T ∈ (accumulated p Q k m).core ∪ (accumulated p Q k m).extra, (∏ q ∈ T, q) ≤ D)
    (positive : ∀ j < m, 0 < blockTrunc (Q j) (fun p : ℕ => (p : ℝ)⁻¹) (2*k j))
    (budget : let v := fun p : ℕ => (p : ℝ)⁻¹
      ∑ j ∈ range m, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1-1/(C : ℝ))
    (long : C*x*D < H) : Erdos687.Y x < H := by
  classical
  let s := accumulated p Q k m
  let F := s.core ∪ s.extra
  let v := fun p : ℕ => (p : ℝ)⁻¹
  have valid := accumulated_valid p Q k m separate
  have inside : ∀ T ∈ F, T ⊆ primesLE x := by
    intro T hT
    rw [← carrier]
    rcases mem_union.mp hT with lo | hi
    · exact valid.1 T lo
    · exact valid.2.1 T hi
  have density := accumulated_fraction p Q k v reciprocal_unit_interval m separate positive (1/(C : ℝ)) (by positivity) budget
  have all : 1 / (x : ℝ) ≤ ∏ i ∈ s.carrier, (1-v i) := by
    change 1 / (x : ℝ) ≤ ∏ i ∈ (accumulated p Q k m).carrier, (1-(i : ℝ)⁻¹)
    rw [carrier]
    exact (two_euler_products x hx).1
  have mean : 1 / ((C : ℝ)*(x : ℝ)) ≤ familySum F v := by
    calc
      _ = (1/(C : ℝ)) * (1/(x : ℝ)) := by
        simp only [one_div, mul_inv_rev]
        ring
      _ ≤ (1/(C : ℝ)) * ∏ i ∈ s.carrier, (1-v i) := mul_le_mul_of_nonneg_left all (by positivity)
      _ ≤ _ := density
  apply Y_lt_of_signed_support F (fun T => (-1 : ℝ)^T.card) inside (fun T _ => by simp) moduli
  · intro a n _hn
    let w := fun p => if p ∈ hitSet x a n then (1 : ℝ) else 0
    have bounded : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by intro i; dsimp [w]; split <;> norm_num
    have site := (accumulated_sandwich p Q k w bounded m separate).1
    have joined : familySum F w = familySum s.core w + familySum s.extra w := Finset.sum_union valid.2.2
    calc
      _ = familySum F w := (familySum_indicators F (hitSet x a n)).symm
      _ ≤ ∏ i ∈ s.carrier, (1-w i) := joined.trans_le site
      _ = _ := by
        change (∏ i ∈ (accumulated p Q k m).carrier, _) = _
        rw [carrier]
        exact hit_indicator_product a n
  · have xp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have strict : (D : ℝ) < (H : ℝ) * (1/((C : ℝ)*(x : ℝ))) := by
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      have le : D * (C*x) < H := by simpa only [Nat.mul_comm D] using long
      exact_mod_cast le
    rw [← block_model_sum]
    exact strict.trans_le (mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg H))

/-- Every finite block decomposition satisfying the displayed elementary
inequalities bounds the original Jacobsthal covering length, for arbitrary residues. -/
theorem Y_lt_of_accumulated {x H D : ℕ} (hx : 1 ≤ x) (p m : ℕ)
    (Q : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (separate : ∀ j < m, Disjoint (accumulated p Q k j).carrier (Q j))
    (carrier : (accumulated p Q k m).carrier = primesLE x)
    (moduli : ∀ T ∈ (accumulated p Q k m).core ∪ (accumulated p Q k m).extra, (∏ q ∈ T, q) ≤ D)
    (positive : ∀ j < m, 0 < blockTrunc (Q j) (fun p : ℕ => (p : ℝ)⁻¹) (2*k j))
    (budget : let v := fun p : ℕ => (p : ℝ)⁻¹
      ∑ j ∈ range m, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1/2)
    (long : 2*x*D < H) : Erdos687.Y x < H := by
  apply Y_lt_of_block_fraction 2 (by decide) hx p m Q k separate carrier moduli positive _ long
  convert budget using 1
  norm_num

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_lt_of_block_fraction
#print axioms Fleet687.Bonferroni.Y_lt_of_accumulated
