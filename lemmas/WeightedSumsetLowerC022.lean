import lemmas.WeightedFiberCauchyC022
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Init.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted finite interval incidence lower bound

Session `sess-20261210-0111-c022`.  Partition an interval into consecutive
blocks of `K + 1` integer positions, apply weighted fiber Cauchy, and retain
only distinct representations with positive sum distance.  This supplies
the finite lower-bound step of the polarized window argument for Erdős
1191(i); no asymptotic or registered parent theorem is asserted here.
-/

open scoped BigOperators

namespace WeightedSumsetLowerC022

/-- Number of blocks of length `K + 1` needed for `M` integer positions.
This is the natural-number formula for `ceil (M / (K + 1))`. -/
def binCount (M K : ℕ) : ℕ := (M + K) / (K + 1)

/-- Every position below `M` lies in one of the ceiling-many blocks. -/
theorem div_lt_binCount {n M K : ℕ} (hn : n < M) :
    n / (K + 1) < binCount M K := by
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos K)).2
  have h := Nat.div_mul_le_self n (K + 1)
  dsimp [binCount]
  nlinarith

/-- Two points above a common origin whose block labels agree are at
natural distance at most `K`. -/
theorem same_bin_dist_le {x y L K : ℕ} (hx : L ≤ x) (hy : L ≤ y)
    (hbin : (x - L) / (K + 1) = (y - L) / (K + 1)) :
    Nat.dist x y ≤ K := by
  have hmodx : (x - L) % (K + 1) < K + 1 := Nat.mod_lt _ (by omega)
  have hmody : (y - L) % (K + 1) < K + 1 := Nat.mod_lt _ (by omega)
  have heqx := Nat.mod_add_div (x - L) (K + 1)
  have heqy := Nat.mod_add_div (y - L) (K + 1)
  rw [hbin] at heqx
  rcases le_total x y with hxy | hyx
  · rw [Nat.dist_eq_sub_of_le hxy]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hyx]
    omega

/-- Unordered pairs of indices with positive coordinate distance at most
`K`, weighted by the product of their weights. -/
def closeWeight {α : Type*} [LinearOrder α] (s : Finset α)
    (f : α → ℕ) (w : α → ℕ) (K : ℕ) : ℕ :=
  ∑ x ∈ s, ∑ y ∈ s with
    x < y ∧ 0 < Nat.dist (f x) (f y) ∧ Nat.dist (f x) (f y) ≤ K,
    w x * w y

/-- Weighted Cauchy in a finite interval, with no truncation or division
in the inequality.  Injectivity excludes zero-distance collisions. -/
theorem weighted_interval_cauchy {α : Type*} [LinearOrder α]
    (s : Finset α) (f : α → ℕ) (w : α → ℕ) (L M K : ℕ)
    (hwindow : ∀ x ∈ s, L ≤ f x ∧ f x < L + M)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    (∑ x ∈ s, w x) ^ 2 ≤
      binCount M K * ((∑ x ∈ s, w x ^ 2) + 2 * closeWeight s f w K) := by
  classical
  let color : α → ℕ := fun x => (f x - L) / (K + 1)
  have hcover : ∀ x ∈ s, color x ∈ Finset.range (binCount M K) := by
    intro x hx
    apply Finset.mem_range.mpr
    apply div_lt_binCount
    have hw := hwindow x hx
    omega
  have hc := WeightedFiberCauchyC022.weighted_fiber_cauchy s
    (Finset.range (binCount M K)) color w (binCount M K) hcover (by simp)
  have hcollision : WeightedFiberCauchyC022.collisionWeight s color w ≤
      closeWeight s f w K := by
    unfold WeightedFiberCauchyC022.collisionWeight closeWeight
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum_of_subset
    intro y hy
    obtain ⟨hys, hxy, hcolor⟩ := Finset.mem_filter.mp hy
    apply Finset.mem_filter.mpr
    refine ⟨hys, hxy, Nat.dist_pos_of_ne ?_, ?_⟩
    · intro hsame
      exact (ne_of_lt hxy) (hinj x hx y hys hsame)
    · exact same_bin_dist_le (hwindow x hx).1 (hwindow y hys).1 hcolor
  exact hc.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 hcollision) _))

/-- Lexicographically oriented close pairs of representations `(a,r)`.
The relation matches the four-case collision upper-bound event set. -/
def lowerCloseEvents (S : Finset (ℕ × ℕ)) (K : ℕ) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (S ×ˢ S).filter fun e =>
    (e.1.1 < e.2.1 ∨ e.1.1 = e.2.1 ∧ e.1.2 < e.2.2) ∧
    0 < Nat.dist (e.1.1 + e.1.2) (e.2.1 + e.2.2) ∧
    Nat.dist (e.1.1 + e.1.2) (e.2.1 + e.2.2) ≤ K

/-- The weighted interval estimate for pair sums, using explicit
lexicographic orientation on the original pair coordinates. -/
theorem weighted_pair_interval (S : Finset (ℕ × ℕ)) (w : ℕ → ℕ) (L M K : ℕ)
    (hwindow : ∀ p ∈ S, L ≤ p.1 + p.2 ∧ p.1 + p.2 < L + M)
    (hinj : ∀ p ∈ S, ∀ r ∈ S, p.1 + p.2 = r.1 + r.2 → p = r) :
    (∑ p ∈ S, w p.1) ^ 2 ≤
      binCount M K * ((∑ p ∈ S, w p.1 ^ 2) +
        2 * ∑ e ∈ lowerCloseEvents S K, w e.1.1 * w e.2.1) := by
  classical
  let T : Finset (ℕ ×ₗ ℕ) := S.map toLex.toEmbedding
  let f : (ℕ ×ₗ ℕ) → ℕ := fun p => (ofLex p).1 + (ofLex p).2
  let v : (ℕ ×ₗ ℕ) → ℕ := fun p => w (ofLex p).1
  have hT (p : ℕ ×ₗ ℕ) (hp : p ∈ T) : ofLex p ∈ S := by
    obtain ⟨p', hp', rfl⟩ := Finset.mem_map.mp hp
    exact hp'
  have hc := weighted_interval_cauchy T f v L M K
    (fun p hp => hwindow (ofLex p) (hT p hp))
    (fun p hp r hr heq => ofLex.injective (hinj (ofLex p) (hT p hp)
      (ofLex r) (hT r hr) heq))
  simpa [T, f, v, closeWeight, lowerCloseEvents,
    Finset.sum_filter, Finset.sum_product, Prod.Lex.toLex_lt_toLex] using hc

/-- Product-set specialization.  The first coordinate carries the weight,
and the second is counted with weight one. -/
theorem weighted_product_interval (P R : Finset ℕ) (w : ℕ → ℕ) (L M K : ℕ)
    (hwindow : ∀ p ∈ P ×ˢ R, L ≤ p.1 + p.2 ∧ p.1 + p.2 < L + M)
    (hinj : ∀ p ∈ P ×ˢ R, ∀ r ∈ P ×ˢ R,
      p.1 + p.2 = r.1 + r.2 → p = r) :
    (∑ a ∈ P, w a) ^ 2 * R.card ^ 2 ≤
      binCount M K * ((∑ a ∈ P, w a ^ 2) * R.card +
        2 * ∑ e ∈ lowerCloseEvents (P ×ˢ R) K, w e.1.1 * w e.2.1) := by
  have hs (g : ℕ → ℕ) : (∑ p ∈ P ×ˢ R, g p.1) = (∑ a ∈ P, g a) * R.card := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.mul_sum, Nat.mul_comm]
    simp
  have hc := weighted_pair_interval (P ×ˢ R) w L M K hwindow hinj
  rw [hs w, hs (fun a => w a ^ 2), mul_pow] at hc
  exact hc

end WeightedSumsetLowerC022

#print axioms WeightedSumsetLowerC022.div_lt_binCount
#print axioms WeightedSumsetLowerC022.same_bin_dist_le
#print axioms WeightedSumsetLowerC022.weighted_interval_cauchy
#print axioms WeightedSumsetLowerC022.weighted_pair_interval
#print axioms WeightedSumsetLowerC022.weighted_product_interval
