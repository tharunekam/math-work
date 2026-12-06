module

prelude
public import BilateralCountingCriterion

@[expose] public section
namespace Erdos41.BilateralConverseBounds
open Set Filter CubicDilationObstruction CubicSlowVariation TwoDilationCounting
open DirectedCountFrequency SamePrimeDrift BilateralCountingCriterion TwoDilationStatistical

private theorem point (A : Set ℕ) (q N w : ℕ) (qp : 0<q) (qcap : q≤3)
    (wp : 0<w) (wn : w≤N) (s : Bool) (δ : ℝ) (dp : 0<δ) (site : Site A q s δ w) :
    δ*(w:ℝ)≤(count A (3*N):ℝ) := by
  have wq : w≤q*w := by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right w (show 1≤q by omega))
  have stop := Nat.mul_le_mul qcap wn
  have D : δ≤density A w ∨ δ≤density A (q*w) := by
    cases s with
    | false =>
      change δ≤-(density A (q*w)-density A w) at site
      left
      linarith [density_pos A (q*w)]
    | true =>
      change δ≤density A (q*w)-density A w at site
      right
      linarith [density_pos A w]
  rcases D with small|large
  · have lower := (le_div_iff₀ (show (0:ℝ)<w by exact_mod_cast wp)).mp small
    exact lower.trans (by exact_mod_cast count_mono A (wq.trans stop))
  · have lower := (le_div_iff₀ (show (0:ℝ)<(q*w:ℕ) by exact_mod_cast Nat.mul_pos qp wp)).mp large
    have compare : (w:ℝ)≤((q*w:ℕ):ℝ) := by exact_mod_cast wq
    exact (mul_le_mul_of_nonneg_left compare dp.le).trans (lower.trans (by exact_mod_cast count_mono A stop))

/-- An exceptional base w≤N must satisfy δw≤C((3N)³). Applying this to the
largest exceptional base bounds its total cardinality without a floor. -/
theorem side_bound (A : Set ℕ) (q : ℕ) (qp : 0<q) (qcap : q≤3)
    (s : Bool) (δ : ℝ) (dp : 0<δ) (N : ℕ) :
    δ*((sideCount A q s δ N):ℝ)≤(count A (3*N):ℝ) := by
  classical
  let T := occurrences (Site A q s δ) N
  by_cases h : T.Nonempty
  · let w := T.max' h
    have mem : w∈T := Finset.max'_mem T h
    obtain ⟨inside,active⟩ := Finset.mem_filter.mp mem
    obtain ⟨wp,wn⟩ := Finset.mem_Icc.mp inside
    have cap := point A q N w qp qcap wp wn s δ dp active
    have sub : T⊆Finset.Icc 1 w := by
      intro x hx
      obtain ⟨bounds,_⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp bounds).1,Finset.le_max' T x hx⟩
    have card : T.card≤w := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using Finset.card_le_card sub
    exact (mul_le_mul_of_nonneg_left (show ((sideCount A q s δ N):ℝ)≤w by exact_mod_cast card) dp.le).trans cap
  · have empty : T=∅ := Finset.not_nonempty_iff_eq_empty.mp h
    change δ*(T.card:ℝ)≤_
    rw [empty]
    simp

theorem bound (A : Set ℕ) (δ : ℝ) (dp : 0<δ) (N : ℕ) :
    δ*((bilateral A δ N):ℝ)≤(count A (3*N):ℝ) := by
  have two (q : ℕ) (qp : 0<q) (qcap : q≤3) : ((twoSigns A q δ N):ℝ)≤(count A (3*N):ℝ)/δ := by
    apply (le_div_iff₀ dp).mpr
    have h : twoSigns A q δ N≤sideCount A q true δ N := min_le_left _ _
    have cast : ((twoSigns A q δ N):ℝ)≤(sideCount A q true δ N:ℝ) := by exact_mod_cast h
    have cap := side_bound A q qp qcap true δ dp N
    linarith [mul_le_mul_of_nonneg_left cast dp.le]
  have le : ((bilateral A δ N):ℝ)≤(count A (3*N):ℝ)/δ := by
    unfold bilateral
    rw [Nat.cast_max]
    exact max_le (two 2 (by decide) (by decide)) (two 3 (by decide) (by decide))
  have h := (le_div_iff₀ dp).mp le
  linarith

end Erdos41.BilateralConverseBounds
#print axioms Erdos41.BilateralConverseBounds.side_bound
#print axioms Erdos41.BilateralConverseBounds.bound
