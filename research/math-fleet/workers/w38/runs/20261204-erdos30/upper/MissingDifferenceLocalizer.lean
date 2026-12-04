import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
A positive difference of a Sidon set has at most one occurrence. On Boolean
points the quartic missing-difference localizer is therefore a square of a
cubic. The polynomial argument below states exactly which degree-six moment
identities transfer the equality of evaluations to a linear functional.
-/

namespace W38.MissingDifferenceLocalizer

open scoped BigOperators

noncomputable section

def site (A : Finset ℕ) (i : ℕ) : ℝ := if i ∈ A then 1 else 0

/-- The occurrence polynomial evaluated on the interval `[0,n)`. -/
def pairStatistic (n h : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n - h), site A i * site A (i + h)

def affineStatistic (n : ℕ) (a : ℝ) (c : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  a + ∑ i ∈ Finset.range n, c i * site A i

theorem lag_start_unique {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) {h i j : ℕ}
    (hh : 0 < h) (hi : i ∈ A) (hih : i + h ∈ A)
    (hj : j ∈ A) (hjh : j + h ∈ A) : i = j := by
  exact (Finset.IsSidon.eq_of_tsub hs hih hi hjh hj (by omega) (by omega) (by omega)).2

theorem pairStatistic_boolean {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (n h : ℕ)
    (hh : 0 < h) : pairStatistic n h A = 0 ∨ pairStatistic n h A = 1 := by
  classical
  by_cases hex : ∃ i ∈ Finset.range (n - h), i ∈ A ∧ i + h ∈ A
  · obtain ⟨i, hi, hia, hih⟩ := hex
    right
    unfold pairStatistic
    calc
      _ = site A i * site A (i + h) := by
        apply Finset.sum_eq_single_of_mem i hi
        intro j _ hji
        by_cases hja : j ∈ A
        · have hjh : j + h ∉ A := fun h' => hji (lag_start_unique hs hh hja h' hia hih)
          simp [site, hjh]
        · simp [site, hja]
      _ = 1 := by simp [site, hia, hih]
  · left
    unfold pairStatistic
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hia : i ∈ A
    · have hih : i + h ∉ A := fun h' => hex ⟨i, hi, hia, h'⟩
      simp [site, hih]
    · simp [site, hia]

/-- Any real statistic can be used pointwise. Choosing an affine statistic gives
exactly the quartic localizer and cubic square in the moment problem. -/
theorem missing_localizer_eq_square {A : Finset ℕ} (hs : IsSidon (A : Set ℕ))
    (n h : ℕ) (hh : 0 < h) (z : ℝ) :
    (1 - pairStatistic n h A) * z ^ 2 = ((1 - pairStatistic n h A) * z) ^ 2 := by
  rcases pairStatistic_boolean hs n h hh with he | he <;> simp [he]

theorem affine_localizer_nonneg {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (n h : ℕ)
    (hh : 0 < h) (a : ℝ) (c : ℕ → ℝ) :
    0 ≤ (1 - pairStatistic n h A) * (affineStatistic n a c A) ^ 2 := by
  rw [missing_localizer_eq_square hs n h hh]
  exact sq_nonneg _

abbrev Poly := MvPolynomial ℕ ℝ
abbrev Moment := Poly →ₗ[ℝ] ℝ

def edge (h i : ℕ) : Poly := MvPolynomial.X i * MvPolynomial.X (i + h)

def occurrence (n h : ℕ) : Poly := ∑ i ∈ Finset.range (n - h), edge h i

def affinePoly (n : ℕ) (a : ℝ) (c : ℕ → ℝ) : Poly :=
  MvPolynomial.C a + ∑ i ∈ Finset.range n, MvPolynomial.C (c i) * MvPolynomial.X i

theorem eval_occurrence (n h : ℕ) (A : Finset ℕ) :
    MvPolynomial.eval (site A) (occurrence n h) = pairStatistic n h A := by
  simp [occurrence, edge, pairStatistic]

theorem eval_affinePoly (n : ℕ) (a : ℝ) (c : ℕ → ℝ) (A : Finset ℕ) :
    MvPolynomial.eval (site A) (affinePoly n a c) = affineStatistic n a c A := by
  simp [affinePoly, affineStatistic]

/-- The two Boolean relations multiplied by the terms needed to reduce each
squared edge, plus the equal-difference relations multiplied by `l²`. For affine
`l` the highest degree occurring here is six. The formula also works for larger
`l` whenever the displayed moments are supplied. -/
structure ConservesLag (L : Moment) (n h : ℕ) (l : Poly) : Prop where
  leftBit : ∀ i ∈ Finset.range (n - h),
    L (((MvPolynomial.X i ^ 2 - MvPolynomial.X i) *
      MvPolynomial.X (i + h) ^ 2) * l ^ 2) = 0
  rightBit : ∀ i ∈ Finset.range (n - h),
    L (((MvPolynomial.X (i + h) ^ 2 - MvPolynomial.X (i + h)) *
      MvPolynomial.X i) * l ^ 2) = 0
  collision : ∀ i ∈ Finset.range (n - h), ∀ j ∈ Finset.range (n - h), i ≠ j →
    L ((edge h i * edge h j) * l ^ 2) = 0

theorem edge_square_conserved {L : Moment} {n h : ℕ} {l : Poly}
    (hc : ConservesLag L n h l) {i : ℕ} (hi : i ∈ Finset.range (n - h)) :
    L ((edge h i * edge h i) * l ^ 2) = L (edge h i * l ^ 2) := by
  have hid : (edge h i * edge h i) * l ^ 2 = edge h i * l ^ 2 +
      ((MvPolynomial.X i ^ 2 - MvPolynomial.X i) * MvPolynomial.X (i + h) ^ 2) * l ^ 2 +
      ((MvPolynomial.X (i + h) ^ 2 - MvPolynomial.X (i + h)) * MvPolynomial.X i) * l ^ 2 := by
    unfold edge
    ring
  rw [hid, map_add, map_add, hc.leftBit i hi, hc.rightBit i hi, add_zero, add_zero]

theorem occurrence_square_conserved {L : Moment} {n h : ℕ} {l : Poly}
    (hc : ConservesLag L n h l) :
    L (occurrence n h ^ 2 * l ^ 2) = L (occurrence n h * l ^ 2) := by
  classical
  let s := Finset.range (n - h)
  have hsum : occurrence n h ^ 2 * l ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (edge h i * edge h j) * l ^ 2 := by
    have hp : (∑ i ∈ s, edge h i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, edge h i * edge h j := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    change (∑ i ∈ s, edge h i) ^ 2 * l ^ 2 = _
    rw [hp]
    simp only [Finset.sum_mul]
  calc
    L (occurrence n h ^ 2 * l ^ 2) =
        ∑ i ∈ s, ∑ j ∈ s, L ((edge h i * edge h j) * l ^ 2) := by
          rw [hsum]
          simp only [map_sum]
    _ = ∑ i ∈ s, L (edge h i * l ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        _ = L ((edge h i * edge h i) * l ^ 2) := by
          apply Finset.sum_eq_single_of_mem i hi
          intro j hj hji
          exact hc.collision i hi j hj (Ne.symm hji)
        _ = _ := edge_square_conserved hc hi
    _ = L (occurrence n h * l ^ 2) := by
      simp only [occurrence, s, Finset.sum_mul, map_sum]

theorem cubic_square_eq_quartic_moment {L : Moment} {n h : ℕ} {l : Poly}
    (hc : ConservesLag L n h l) :
    L (((1 - occurrence n h) * l) ^ 2) = L ((1 - occurrence n h) * l ^ 2) := by
  have hid : ((1 - occurrence n h) * l) ^ 2 = (1 - occurrence n h) * l ^ 2 +
      (occurrence n h ^ 2 * l ^ 2 - occurrence n h * l ^ 2) := by ring
  rw [hid, map_add, map_sub, occurrence_square_conserved hc, sub_self, add_zero]

/-- A negative value on this quartic rules out every degree-six square-positive
extension satisfying the listed moment equations. Only the single matching
quartic and the single cubic test square are required. A linear functional on
all raw polynomials is used as notation for its finite list of relevant values. -/
theorem negative_quartic_forbids_extension (L4 : Moment) (n h : ℕ)
    (a : ℝ) (c : ℕ → ℝ)
    (hneg : L4 ((1 - occurrence n h) * (affinePoly n a c) ^ 2) < 0) :
    ¬ ∃ L6 : Moment, ConservesLag L6 n h (affinePoly n a c) ∧
      L6 ((1 - occurrence n h) * (affinePoly n a c) ^ 2) =
        L4 ((1 - occurrence n h) * (affinePoly n a c) ^ 2) ∧
      0 ≤ L6 (((1 - occurrence n h) * affinePoly n a c) ^ 2) := by
  rintro ⟨L6, hc, hmatch, hpos⟩
  rw [cubic_square_eq_quartic_moment hc, hmatch] at hpos
  exact (not_lt_of_ge hpos) hneg

/-- A normalized linear moment functional which is nonnegative on the proposed
squares and vanishes on the proposed constrained multiples excludes the claimed
polynomial identity with constant `-1`. For degree four take square factors of
degree at most two and equality-constraint multiples of degree at most four. -/
theorem no_normalized_sos_certificate {ι κ : Type*} (L : Moment)
    (s : Finset ι) (t : Finset κ) (f : ι → Poly) (g : κ → Poly)
    (hunit : L 1 = 1) (hsq : ∀ i ∈ s, 0 ≤ L ((f i) ^ 2))
    (hzero : ∀ j ∈ t, L (g j) = 0) :
    ¬ (-1 : Poly) = (∑ i ∈ s, (f i) ^ 2) + ∑ j ∈ t, g j := by
  intro heq
  have himage := congrArg (fun p : Poly => L p) heq
  have hz : ∑ j ∈ t, L (g j) = 0 := Finset.sum_eq_zero hzero
  have hn : 0 ≤ ∑ i ∈ s, L ((f i) ^ 2) := Finset.sum_nonneg hsq
  change L (-1) = L ((∑ i ∈ s, (f i) ^ 2) + ∑ j ∈ t, g j) at himage
  simp only [map_neg, hunit, map_add, map_sum, hz, add_zero] at himage
  rw [← himage] at hn
  exact (not_lt_of_ge hn) (neg_lt_zero.mpr zero_lt_one)

end

end W38.MissingDifferenceLocalizer
