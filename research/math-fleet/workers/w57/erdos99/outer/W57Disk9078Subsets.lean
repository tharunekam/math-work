import W57Disk9078Plane
import FormalConjectures.ErdosProblems.«99»

/-! Exact-cardinality trial configurations for the canonical Erdős 99 minimization. -/

open Set Metric

namespace W57.Disk9078

/-- The planar certificate uses the same minimum-distance predicate as the upstream problem. -/
theorem minimumOne_iff_hasMinDist1 (A : Finset Plane) :
    minimumOne A ↔ Erdos99.HasMinDist1 A := Iff.rfl

/-- Keep a prescribed unit-distance pair when selecting any smaller admissible cardinality. -/
theorem subset_with_unit_pair {C : Finset Plane} (hC : Erdos99.HasMinDist1 C)
    {p q : Plane} (hp : p ∈ C) (hq : q ∈ C) (hpq : dist p q = 1)
    {n : ℕ} (hn : 2 ≤ n) (hcard : n ≤ C.card) :
    ∃ B ⊆ C, B.card = n ∧ p ∈ B ∧ q ∈ B ∧ Erdos99.HasMinDist1 B := by
  classical
  have hpq' : p ≠ q := by
    rintro rfl
    simpa using hpq
  have hpair : ({p,q} : Finset Plane) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  obtain ⟨B,hkeep,hsub,hsize⟩ := Finset.exists_subsuperset_card_eq hpair
    (by simpa only [Finset.card_pair hpq'] using hn) hcard
  have hpB : p ∈ B := hkeep (by simp)
  have hqB : q ∈ B := hkeep (by simp)
  exact ⟨B,hsub,hsize,hpB,hqB,
    fun x hx y hy hxy => hC.1 x (hsub hx) y (hsub hy) hxy,
    p,hpB,q,hqB,hpq⟩

/-- An optimizer at cardinality `n` is bounded by the diameter of every admissible
trial configuration with at least `n` points, provided `n ≥ 2`. -/
theorem optimizer_le_of_larger_trial {A C : Finset Plane} {n : ℕ}
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hC : Erdos99.HasMinDist1 C) (hn : 2 ≤ n) (hcard : n ≤ C.card) :
    diam (A : Set Plane) ≤ diam (C : Set Plane) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := hC.2
  obtain ⟨B,hsub,hsize,_,_,hB⟩ := subset_with_unit_pair hC hp hq hpq hn hcard
  have hmem : B ∈ {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} := ⟨hsize,hB⟩
  exact (hmin hmem).trans (diam_mono (Finset.coe_subset.mpr hsub) C.finite_toSet.isBounded)

/-- Every canonical minimizer at each cardinality from 2 through 9078 has diameter
at most `√9997`, strictly below 100. -/
theorem canonical_optimizer_bound {A : Finset Plane} {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 9078)
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A) :
    diam (A : Set Plane) ≤ Real.sqrt 9997 ∧ diam (A : Set Plane) < 100 := by
  have h := optimizer_le_of_larger_trial hmin ((minimumOne_iff_hasMinDist1 _).mp plane_minimum)
    hn (by simpa only [plane_card] using hN)
  exact ⟨h.trans plane_diameter, (h.trans plane_diameter).trans_lt diameter_lt_hundred⟩

/-- An actual minimizer of diameter above `√9997` must have at least 9079 points. -/
theorem card_ge_9079_of_large_diameter {A : Finset Plane} {n : ℕ} (hc : A.card = n)
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hD : Real.sqrt 9997 < diam (A : Set Plane)) : 9079 ≤ n := by
  obtain ⟨p,hp,q,hq,hpq⟩ := hA.2
  have hpq' : p ≠ q := by
    rintro rfl
    simpa using hpq
  have hn := Finset.one_lt_card.mpr ⟨p,hp,q,hq,hpq'⟩
  rw [hc] at hn
  by_contra! hsmall
  exact hD.not_ge (canonical_optimizer_bound hn (by omega) hmin).1

#print axioms canonical_optimizer_bound
#print axioms card_ge_9079_of_large_diameter

end W57.Disk9078
