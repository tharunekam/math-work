import BlockThirty
import SieveDensity

/-! Uniform lower counts of sites avoiding every prescribed small-prime class. -/

namespace Fleet687.Bonferroni

open Finset Nat

def survivors (x H : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Icc 1 H).filter (fun n => ¬ (hitSet x a n).Nonempty)

theorem block_survivor_count {x H D : ℕ} (a : ℕ → ℕ) (p m : ℕ)
    (Q : ℕ → Finset ℕ) (k : ℕ → ℕ) (keep : ℝ) (keep0 : 0 ≤ keep)
    (separate : ∀ j < m, Disjoint (accumulated p Q k j).carrier (Q j))
    (carrier : (accumulated p Q k m).carrier = primesLE x)
    (moduli : ∀ T ∈ (accumulated p Q k m).core ∪ (accumulated p Q k m).extra, (∏ q ∈ T, q) ≤ D)
    (positive : ∀ j < m, 0 < blockTrunc (Q j) (fun p : ℕ => (p : ℝ)⁻¹) (2*k j))
    (budget : let v := fun p : ℕ => (p : ℝ)⁻¹
      ∑ j ∈ range m, (blockTrunc (Q j) v (2*k j) - blockTrunc (Q j) v (2*k j+1)) /
        blockTrunc (Q j) v (2*k j) ≤ 1-keep) :
    (H : ℝ)*(keep*survivalDensity x) - D ≤ (survivors x H a).card := by
  classical
  let s := accumulated p Q k m
  let F := s.core ∪ s.extra
  let v := fun q : ℕ => (q : ℝ)⁻¹
  have valid := accumulated_valid p Q k m separate
  have inside : ∀ T ∈ F, T ⊆ primesLE x := by
    intro T hT
    rw [← carrier]
    rcases mem_union.mp hT with lo | hi
    · exact valid.1 T lo
    · exact valid.2.1 T hi
  have bound : (F.card : ℝ) ≤ D := by
    exact_mod_cast prime_support_card_le F D (fun T hT _ hp => prime_of_mem_primesLE (inside T hT hp)) moduli
  have model : keep*survivalDensity x ≤ familySum F v := by
    unfold survivalDensity
    rw [← carrier]
    exact accumulated_fraction p Q k v reciprocal_unit_interval m separate positive keep keep0 budget
  have point (n : ℕ) :
      (∑ T ∈ F, if T ⊆ hitSet x a n then (-1 : ℝ)^T.card else 0) ≤
        if (hitSet x a n).Nonempty then 0 else 1 := by
    let w := fun q => if q ∈ hitSet x a n then (1 : ℝ) else 0
    have bounds : ∀ q, 0 ≤ w q ∧ w q ≤ 1 := by intro q; dsimp [w]; split <;> norm_num
    have estimate := (accumulated_sandwich p Q k w bounds m separate).1
    have joined : familySum F w = familySum s.core w + familySum s.extra w := Finset.sum_union valid.2.2
    calc
      _ = familySum F w := (familySum_indicators F (hitSet x a n)).symm
      _ ≤ ∏ q ∈ s.carrier, (1-w q) := joined.trans_le estimate
      _ = _ := by
        change (∏ q ∈ (accumulated p Q k m).carrier, _) = _
        rw [carrier]
        exact hit_indicator_product a n
  calc
    _ ≤ (H : ℝ)*familySum F v-F.card :=
      sub_le_sub (mul_le_mul_of_nonneg_left model (Nat.cast_nonneg H)) bound
    _ = (H : ℝ)*(∑ T ∈ F, (-1 : ℝ)^T.card*subsetWeight T)-F.card := by
      rw [block_model_sum]
    _ ≤ ∑ n ∈ Icc 1 H, ∑ T ∈ F, if T ⊆ hitSet x a n then (-1 : ℝ)^T.card else 0 :=
      signed_support_rounding a F _ inside (fun T _ => by simp)
    _ ≤ ∑ n ∈ Icc 1 H, if (hitSet x a n).Nonempty then (0 : ℝ) else 1 :=
      sum_le_sum fun n _ => point n
    _ = ∑ _n ∈ survivors x H a, (1 : ℝ) := by
      unfold survivors
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hit : (hitSet x a n).Nonempty <;> simp [hit]
    _ = _ := by simp

/-- The full support of the degree-thirty sieve also gives a count of survivors,
uniformly over all residues and over every interval length. -/
theorem factorial_survivor_count (x H : ℕ) (hx : 2 ≤ x) (a : ℕ → ℕ) :
    (H : ℝ)/4*survivalDensity x - ((2^23*x^29 : ℕ) : ℝ) ≤ (survivors x H a).card := by
  let m := (x.log2+1).log2+1
  have window := canonical_block_window x hx
  have data := scale_setup x m factorialBlockOrder hx window.1
  let D := 2*(x^7*(blockScale m)^11)
  have cap : D ≤ 2^23*x^29 := by
    calc
      D ≤ 2*(x^7*((2*x)^2)^11) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left window.2 11))
      _ = _ := by ring
  have capR : (D : ℝ) ≤ ((2^23*x^29 : ℕ) : ℝ) := by exact_mod_cast cap
  have estimates := factorial_block_moments x m
  have lower : (H : ℝ)*((1/4)*survivalDensity x)-D ≤ (survivors x H a).card := by
    apply block_survivor_count a 2 m (reversedScaleBlock x m) factorialBlockOrder (1/4)
      (by norm_num) data.1 data.2 (capped_order_moduli x m 3 hx (by dsimp [m]; omega) data.1)
      estimates.1
    convert estimates.2 using 1 <;> norm_num
  rw [show (H : ℝ)/4*survivalDensity x = (H : ℝ)*((1/4)*survivalDensity x) by ring]
  exact (sub_le_sub_left capR _).trans lower

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.block_survivor_count
#print axioms Fleet687.Bonferroni.factorial_survivor_count
