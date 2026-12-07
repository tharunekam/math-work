import BlockCanonical

/-! A signed-support bound retaining the actual prime density. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem Y_lt_of_block_density {x H D : ℕ} (C : ℕ) (hC : 0 < C) (p m : ℕ)
    (Q : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (separate : ∀ j < m, Disjoint (accumulated p Q k j).carrier (Q j))
    (carrier : (accumulated p Q k m).carrier = primesLE x)
    (moduli : ∀ T ∈ (accumulated p Q k m).core ∪ (accumulated p Q k m).extra, (∏ q ∈ T, q) ≤ D)
    (positive : ∀ j < m, 0 < blockTrunc (Q j) (fun p : ℕ => (p : ℝ)⁻¹) (2*k j))
    (budget : let v := fun p : ℕ => (p : ℝ)⁻¹
      ∑ j ∈ range m, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1-1/(C : ℝ))
    (long : (D : ℝ) < (H : ℝ)*(∏ i ∈ primesLE x, (1-(i : ℝ)⁻¹))/(C : ℝ)) : Erdos687.Y x < H := by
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
  have mean : (1/(C : ℝ))*(∏ i ∈ primesLE x, (1-(i : ℝ)⁻¹)) ≤ familySum F v := by
    change _ ≤ familySum ((accumulated p Q k m).core ∪ (accumulated p Q k m).extra) v
    simpa only [s, v, carrier] using density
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
  · rw [← block_model_sum]
    calc
      (D : ℝ) < (H : ℝ)*(∏ i ∈ primesLE x, (1-(i : ℝ)⁻¹))/(C : ℝ) := long
      _ = (H : ℝ)*((1/(C : ℝ))*(∏ i ∈ primesLE x, (1-(i : ℝ)⁻¹))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg H)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.Y_lt_of_block_density
