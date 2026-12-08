import Mathlib

namespace W163.AdaptiveQuadraticCut

-- Scalar endpoint of the Gram-packing argument.
theorem gramPacking (r e η : ℝ) (hr : 0 < r) (hη : 0 ≤ η)
    (he : η < e^2) (h : r^2 * e^2 ≤ r + r*(r-1)*η) :
    r ≤ 1 / (e^2-η) := by
  have h' : r * (r * (e^2-η)) ≤ r * (1-η) := by
    nlinarith only [h]
  have h'' : r * (e^2-η) ≤ 1-η := (mul_le_mul_left hr).mp h'
  apply (le_div_iff₀ (sub_pos.mpr he)).2
  linarith

-- A finite sum estimate, using the weaker but sufficient r+r²η bound.
open scoped BigOperators

theorem gramSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ι → ι → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hd : ∀ i, G i i ≤ 1) (ho : ∀ i j, i ≠ j → G i j ≤ η) :
    (∑ i : ι, ∑ j : ι, G i j) ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * η + 1) := by
  classical
  have hrow (i : ι) :
      (∑ j : ι, (η + if j = i then (1 : ℝ) else 0)) =
        (Fintype.card ι : ℝ) * η + 1 := by
    rw [Finset.sum_add_distrib]
    simp [nsmul_eq_mul]
  calc
    (∑ i : ι, ∑ j : ι, G i j) ≤
        ∑ i : ι, ∑ j : ι, (η + if j = i then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        simp only [if_pos rfl]
        linarith [hd i]
      · simp only [if_neg h, add_zero]
        exact ho i j (Ne.symm h)
    _ = _ := by
      simp_rw [hrow]
      simp [nsmul_eq_mul]

theorem weakGramPacking (r e η : ℝ) (hr : 0 < r)
    (he : η < e^2) (h : r^2 * e^2 ≤ r + r^2*η) :
    r ≤ 1 / (e^2-η) := by
  have h' : r * (r * (e^2-η)) ≤ r * 1 := by
    nlinarith only [h]
  exact (le_div_iff₀ (sub_pos.mpr he)).2 ((mul_le_mul_left hr).mp h')

-- A two-term step of even/odd mask multiplication.
theorem sharedMaskCancel : ∀ a b c : Bool,
    ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide

-- Rectangle expansion of B(x∧y,s∧x), abstracting its eight bilinear entries.
theorem rectangleFirst : ∀ a b c d e f g h : Bool,
    (a ^^ (a ^^ b ^^ c ^^ d) ^^ (a ^^ e) ^^
      (a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g ^^ h)) = (f ^^ g ^^ h) := by decide

-- Indicator of a pair of Boolean constraints, the elementary Fourier step.
theorem indicatorTwo : ∀ a b : Bool,
    (if a = false ∧ b = false then (4 : ℤ) else 0) =
      (1 + (if a then (-1 : ℤ) else 1)) *
      (1 + (if b then (-1 : ℤ) else 1)) := by decide

-- The old candidate constraints and the new link constraints are exactly
-- the full candidate constraints after adding one anchor.
theorem candidateStep {V : Type*} (A : Set V) (C : V → V → V → Bool)
    (a x : V) (b : Bool) (ha : a ∉ A)
    (hs : ∀ u v w, C u v w = C v u w) :
    (∀ u ∈ insert a A, ∀ v ∈ insert a A, u ≠ v → C u v x = b) ↔
      ((∀ u ∈ A, ∀ v ∈ A, u ≠ v → C u v x = b) ∧
        (∀ u ∈ A, C u a x = b)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro u hu v hv hne
      exact h u (Set.mem_insert_of_mem a hu) v (Set.mem_insert_of_mem a hv) hne
    · intro u hu
      exact h u (Set.mem_insert_of_mem a hu) a (Set.mem_insert a A)
        (fun he => ha (he ▸ hu))
  · rintro ⟨h, hlink⟩ u hu v hv hne
    rcases Set.mem_insert_iff.mp hu with hu | hu
    · subst u
      rcases Set.mem_insert_iff.mp hv with hv | hv
      · exact (hne hv.symm).elim
      · rw [hs]
        exact hlink v hv
    · rcases Set.mem_insert_iff.mp hv with hv | hv
      · subst v
        exact hlink u hu
      · exact h u hu v hv hne

#print axioms gramPacking
#print axioms gramSum
#print axioms weakGramPacking
#print axioms sharedMaskCancel
#print axioms rectangleFirst
#print axioms indicatorTwo
#print axioms candidateStep
end W163.AdaptiveQuadraticCut
