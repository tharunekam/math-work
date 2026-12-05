import FormalConjecturesUtil

/-! Counting changes on a sparse set of edited marks and transferring relative densities. -/

namespace W96SparseEdits

open Set Filter
open scoped Topology

/-- A growing scale bounds the absolute error linearly and the denominator
from below quadratically. The normalized error then tends to zero. -/
theorem scaled_budget_zero {E W r : ℕ → ℝ} {C : ℝ}
    (grows : Tendsto r atTop atTop) (budget : ∀ᶠ x in atTop, |E x| ≤ C*r x)
    (reserve : ∀ᶠ x in atTop, (r x)^2 ≤ W x) :
    Tendsto (fun x => E x / W x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have large := (Filter.tendsto_atTop.mp grows) (max 1 (C/ε+1))
  filter_upwards [large, budget, reserve] with x hx hb hw
  have hr : 0 < r x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((le_max_left _ _).trans hx)
  have hpos : 0 < W x := (pow_pos hr 2).trans_le hw
  have hcr : C < ε*r x := by
    have below : C/ε < C/ε+1 := by linarith
    have divsmall : C/ε < r x := below.trans_le ((le_max_right _ _).trans hx)
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp divsmall
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  calc
    |E x| ≤ C*r x := hb
    _ < (ε*r x)*r x := mul_lt_mul_of_pos_right hcr hr
    _ = ε*(r x)^2 := by ring
    _ ≤ ε*W x := mul_le_mul_of_nonneg_left hw hε.le

/-- In particular a quadratic stage-edit budget is negligible against a
quartic reserve at growing natural stage indices. -/
theorem quadratic_edits_zero {E W : ℕ → ℝ} {k : ℕ → ℕ} {C : ℝ}
    (grows : Tendsto k atTop atTop)
    (budget : ∀ᶠ x in atTop, |E x| ≤ C*((k x : ℝ)+1)^2)
    (reserve : ∀ᶠ x in atTop, ((k x : ℝ)+1)^4 ≤ W x) :
    Tendsto (fun x => E x / W x) atTop (𝓝 0) := by
  refine scaled_budget_zero (r := fun x => ((k x : ℝ)+1)^2) ?_ budget ?_
  · rw [Filter.tendsto_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    filter_upwards [(Filter.tendsto_atTop.mp grows) N] with x hx
    have hk : (N : ℝ) ≤ (k x : ℝ) := by exact_mod_cast hx
    have hn : (0 : ℝ) ≤ k x := by positivity
    nlinarith [sq_nonneg (k x : ℝ)]
  · filter_upwards [reserve] with x hx
    calc
      (((k x : ℝ)+1)^2)^2 = ((k x : ℝ)+1)^4 := by ring
      _ ≤ W x := hx

/-- The case of finitely many edits requires only growth of the denominator. -/
theorem bounded_edits_zero {E W : ℕ → ℝ} {C : ℝ}
    (budget : ∀ᶠ x in atTop, |E x| ≤ C) (grows : Tendsto W atTop atTop) :
    Tendsto (fun x => E x / W x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have large := (Filter.tendsto_atTop.mp grows) (max 1 (C/ε+1))
  filter_upwards [large, budget] with x hx hb
  have hpos : 0 < W x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    ((le_max_left _ _).trans hx)
  have below : C/ε < C/ε+1 := by linarith
  have hdiv : C/ε < W x := below.trans_le ((le_max_right _ _).trans hx)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  exact hb.trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hdiv)

/-- Counts are taken through the given positive cutoff. -/
noncomputable def count (A : Set ℕ) (x : ℕ) : ℕ := (A ∩ Icc 1 x).ncard

/-- Marks whose membership differs between the two sets. -/
def edits (A B : Set ℕ) : Set ℕ := (A \ B) ∪ (B \ A)

private theorem cover_count {A B E : Set ℕ} (cover : A ⊆ B ∪ E) (x : ℕ) :
    count A x ≤ count B x + count E x := by
  have sub : A ∩ Icc 1 x ⊆ (B ∩ Icc 1 x) ∪ (E ∩ Icc 1 x) := by
    rintro z ⟨hz, hi⟩
    rcases cover hz with hb | he
    · exact Or.inl ⟨hb,hi⟩
    · exact Or.inr ⟨he,hi⟩
  have fb : (B ∩ Icc 1 x).Finite := (finite_Icc 1 x).subset inter_subset_right
  have fe : (E ∩ Icc 1 x).Finite := (finite_Icc 1 x).subset inter_subset_right
  exact (Set.ncard_le_ncard sub (fb.union fe)).trans (Set.ncard_union_le _ _)

/-- The global edit count controls the restricted count difference on every
test set, even when the test set itself is arbitrarily sparse. -/
theorem count_error (A B P : Set ℕ) (x : ℕ) :
    |(count (A ∩ P) x : ℝ)-(count (B ∩ P) x : ℝ)| ≤ count (edits A B) x := by
  have ab : A ∩ P ⊆ (B ∩ P) ∪ edits A B := by
    rintro z ⟨ha,hp⟩
    by_cases hb : z ∈ B
    · exact Or.inl ⟨hb,hp⟩
    · exact Or.inr (Or.inl ⟨ha,hb⟩)
  have ba : B ∩ P ⊆ (A ∩ P) ∪ edits A B := by
    rintro z ⟨hb,hp⟩
    by_cases ha : z ∈ A
    · exact Or.inl ⟨ha,hp⟩
    · exact Or.inr (Or.inr ⟨hb,ha⟩)
  have h₁ : (count (A ∩ P) x : ℝ) ≤ (count (B ∩ P) x : ℝ) + count (edits A B) x := by
    exact_mod_cast cover_count ab x
  have h₂ : (count (B ∩ P) x : ℝ) ≤ (count (A ∩ P) x : ℝ) + count (edits A B) x := by
    exact_mod_cast cover_count ba x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Vanishing normalized edits preserve every restricted density with the
same denominator. In particular the denominator can count the test set. -/
theorem transfer_density {A B P : Set ℕ} {W : ℕ → ℝ} {δ : ℝ}
    (nonneg : ∀ᶠ x in atTop, 0 ≤ W x)
    (tiny : Tendsto (fun x => (count (edits A B) x : ℝ)/W x) atTop (𝓝 0))
    (density : Tendsto (fun x => (count (B ∩ P) x : ℝ)/W x) atTop (𝓝 δ)) :
    Tendsto (fun x => (count (A ∩ P) x : ℝ)/W x) atTop (𝓝 δ) := by
  have zero : Tendsto (fun x => ((count (A ∩ P) x : ℝ)-(count (B ∩ P) x : ℝ))/W x)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp tiny) ε hε, nonneg] with x hx hw
    rw [Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg hw]
    exact (div_le_div_of_nonneg_right (count_error A B P x) hw).trans_lt ((le_abs_self _).trans_lt hx)
  simpa only [sub_div, sub_add_cancel, zero_add] using zero.add density

end W96SparseEdits
