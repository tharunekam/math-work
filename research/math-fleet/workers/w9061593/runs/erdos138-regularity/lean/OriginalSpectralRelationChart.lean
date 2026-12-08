import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Tactic

open Finset MvPolynomial
open scoped BigOperators

namespace E138Regularity.SpectralRelationChart

noncomputable def accidentalSiteSet {n : ℕ} {I R : Type*} [Fintype I]
    [CommRing R] [IsDomain R] [DecidableEq R] (P : I → MvPolynomial (Fin n) R)
    (S : Fin n → Finset R) : Finset (Fin n → R) := by
  classical
  exact (Fintype.piFinset S).filter fun x => ∃ i, MvPolynomial.eval x (P i) = 0

/-- All accidental identities of an entire family of nonzero multiaffine polynomials on actual
equal-size physical progression axes. Each axis may have a different set of original sites. -/
theorem original_accidental_relation_fraction {n L : ℕ} {I R : Type*} [Fintype I]
    [CommRing R] [IsDomain R] [DecidableEq R] (P : I → MvPolynomial (Fin n) R)
    (nonzero : ∀ i, P i ≠ 0) (multiaffine : ∀ i j, (P i).degreeOf j ≤ 1)
    (S : Fin n → Finset R) (width : ∀ j, (S j).card = L) :
    ((accidentalSiteSet P S).card : ℚ≥0) / (L : ℚ≥0)^n ≤
      (n : ℚ≥0) * (Fintype.card I : ℚ≥0) / L := by
  classical
  let Q := ∏ i, P i
  have live : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => nonzero i)
  have same : accidentalSiteSet P S = (Fintype.piFinset S).filter fun x => MvPolynomial.eval x Q = 0 := by
    ext x
    simp only [accidentalSiteSet, Q, Finset.mem_filter, map_prod, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and]
  have deg (j : Fin n) : Q.degreeOf j ≤ Fintype.card I := calc
    _ ≤ ∑ i, (P i).degreeOf j := MvPolynomial.degreeOf_prod_le j Finset.univ P
    _ ≤ ∑ _i : I, 1 := Finset.sum_le_sum fun i _ => multiaffine i j
    _ = _ := by simp
  rw [same]
  calc
    _ ≤ ∑ j : Fin n, ((Q.degreeOf j : ℕ) : ℚ≥0) / L := by
      simpa [width] using MvPolynomial.schwartz_zippel_sum_degreeOf live S
    _ ≤ ∑ _j : Fin n, (Fintype.card I : ℚ≥0) / L := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div_of_nonneg_right (by exact_mod_cast deg j) (by positivity)
    _ = _ := by simp [mul_div_assoc]

/-- At any retained site the actual symmetry of a real spectrum induces a polynomial partner,
provided the nonidentically-zero pair sums have already been tested on that site. -/
theorem one_site_forces_global_opposite_labels {n : ℕ} {I R : Type*} [CommRing R]
    (P : I → MvPolynomial (Fin n) R) (x : Fin n → R)
    (symmetry : ∀ i, ∃ j, MvPolynomial.eval x (P j) = -MvPolynomial.eval x (P i))
    (detect : ∀ i j, MvPolynomial.eval x (P i + P j) = 0 → P i + P j = 0) :
    ∀ i, ∃ j, P j = -P i := by
  intro i
  obtain ⟨j,e⟩ := symmetry i
  have zero : MvPolynomial.eval x (P i + P j) = 0 := by rw [map_add,e,add_neg_cancel]
  exact ⟨j,eq_neg_of_add_eq_zero_right (detect i j zero)⟩

end E138Regularity.SpectralRelationChart
