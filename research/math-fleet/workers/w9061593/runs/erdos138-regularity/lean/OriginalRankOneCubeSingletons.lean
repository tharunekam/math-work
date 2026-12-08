import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

private def binaryField {K : Type*} [Field K] (b : Bool) : K := if b then 1 else 0

/-- Each point of the real indexing cube, before any coincidences. -/
def physicalCornerSite {I K : Type*} [Fintype I] [Field K] (h : I → K) (u : I → Bool) : K :=
  ∑ i, binaryField (u i) * h i

def physicalMaskDifference {I K : Type*} [Field K] (u v : I → Bool) (i : I) : K :=
  binaryField (u i) - binaryField (v i)

private theorem proportional_bit_difference {K : Type*} [Field K] (a b e f : Bool)
    (different : a ≠ b) (z : K)
    (proportional : binaryField a - binaryField b = z * (binaryField e - binaryField f)) :
    z = 1 ∨ z = -1 := by
  cases a <;> cases b <;> cases e <;> cases f <;> simp_all [binaryField]
    <;> first | left; linear_combination proportional | right; linear_combination proportional
      | left; linear_combination -proportional | right; linear_combination -proportional

private theorem recover_oriented_bits {K : Type*} [Field K] (two : (2 : K) ≠ 0)
    (a b e f : Bool) (different : e ≠ f)
    (same : (binaryField a : K) - binaryField b = binaryField e - binaryField f) :
    a = e ∧ b = f := by
  cases a <;> cases b <;> cases e <;> cases f <;> simp_all [binaryField]
    <;> exfalso <;> apply two <;> first | linear_combination same | linear_combination -same

/-- A nontrivial binary-corner collision in a one-dimensional relation space uses one of its
two signed generators, even when the ambient scalar field is finite. -/
theorem unit_multiple_of_corner_relation {I K : Type*} [Field K] (a b e f : I → Bool)
    (different : a ≠ b) (z : K)
    (multiple : ∀ i, physicalMaskDifference a b i = z * physicalMaskDifference e f i) :
    z = 1 ∨ z = -1 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! equal
    exact different (funext equal)
  exact proportional_bit_difference (a i) (b i) (e i) (f i) hi z (multiple i)

/-- If the only possible nonzero collision directions span a given ternary line having
two nonzero coordinates, any corner taking opposite endpoint choices on those two
coordinates is a genuine singleton in the original cube. -/
theorem mixed_endpoint_is_singleton {I K : Type*} [Fintype I] [Field K] (two : (2 : K) ≠ 0)
    (h : I → K) (e f x : I → Bool) (i j : I)
    (di : e i ≠ f i) (dj : e j ≠ f j) (xi : x i = e i) (xj : x j = f j)
    (line : ∀ u v : I → Bool, u ≠ v → physicalCornerSite h u = physicalCornerSite h v →
      ∃ z : K, ∀ k, physicalMaskDifference u v k = z * physicalMaskDifference e f k) :
    ∀ y, physicalCornerSite h x = physicalCornerSite h y → x = y := by
  intro y coincidence
  by_contra different
  obtain ⟨z, hz⟩ := line x y different coincidence
  rcases unit_multiple_of_corner_relation x y e f different z hz with plus | minus
  · have equal : (physicalMaskDifference x y j : K) = physicalMaskDifference e f j := by
      simpa only [plus, one_mul] using hz j
    have oriented := recover_oriented_bits two (x j) (y j) (e j) (f j) dj equal
    exact dj (oriented.1.symm.trans xj)
  · have reversed : (physicalMaskDifference x y i : K) = physicalMaskDifference f e i := by
      rw [hz i, minus]
      unfold physicalMaskDifference
      ring
    have oriented := recover_oriented_bits two (x i) (y i) (f i) (e i) (Ne.symm di) reversed
    exact di (xi.symm.trans oriented.1)

end E138Regularity.GowersIndicatorTransfer
