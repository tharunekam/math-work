import FiveGenericOddPoints
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd
noncomputable section

/-- A regular place at which both point generators vanish admits
every denominator in the actual source-point localization. -/
theorem source_point_localization_values
    {k L A : Type*} [Field k] [Field L] [CommRing A]
    (P : k[X]) (u v : k) (point : v ^ 2 = P.eval u)
    [(pointIdeal P u v).IsPrime]
    [Algebra (doubleCover P) A]
    [IsLocalization (pointIdeal P u v).primeCompl A]
    (ν : Valuation L ℤᵐ⁰)
    (j : doubleCover P →+* L) (f : A →+* L)
    (compatible : f.comp (algebraMap (doubleCover P) A) = j)
    (regular : ∀ a : doubleCover P, ν (j a) ≤ 1)
    (abscissa : ν (j (xcoord P - scalar P u)) < 1)
    (ordinate : ν (j (ycoord P - scalar P v)) < 1) :
    ∀ a : A, ν (f a) ≤ 1 := by
  let O := ν.valuationSubring
  let g : doubleCover P →+* O :=
    { toFun := fun a => ⟨j a, regular a⟩
      map_one' := Subtype.ext j.map_one
      map_mul' a b := Subtype.ext (j.map_mul a b)
      map_zero' := Subtype.ext j.map_zero
      map_add' a b := Subtype.ext (j.map_add a b) }
  let M := (IsLocalRing.maximalIdeal O).comap g
  have prime : M.IsPrime := Ideal.IsPrime.comap g
  have contains : pointIdeal P u v ≤ M := by
    apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      change g (ycoord P - scalar P v) ∈ IsLocalRing.maximalIdeal O
      exact ν.mem_maximalIdeal_iff.mpr ordinate
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      change g (xcoord P - scalar P u) ∈ IsLocalRing.maximalIdeal O
      exact ν.mem_maximalIdeal_iff.mpr abscissa
  have kernel : M = pointIdeal P u v :=
    ((point_maximal P u v point).eq_of_le prime.ne_top contains).symm
  have denominator_value (a : doubleCover P) (outside : a ∉ pointIdeal P u v) :
      ν (j a) = 1 := by
    apply le_antisymm (regular a)
    by_contra lower
    have member : a ∈ M := by
      change g a ∈ IsLocalRing.maximalIdeal O
      exact ν.mem_maximalIdeal_iff.mpr (lt_of_not_ge lower)
    rw [kernel] at member
    exact outside member
  have coefficients (a : doubleCover P) :
      f (algebraMap (doubleCover P) A a) = j a :=
    RingHom.congr_fun compatible a
  intro z
  obtain ⟨⟨a, s⟩, expression⟩ := IsLocalization.surj (pointIdeal P u v).primeCompl z
  have values := congrArg ν (congrArg f expression)
  simp only [_root_.map_mul, coefficients, denominator_value s s.property, mul_one] at values
  rw [values]
  exact regular a

#print axioms source_point_localization_values

end
end BealCM.FiveFibre.ProjectiveCorrespondence
