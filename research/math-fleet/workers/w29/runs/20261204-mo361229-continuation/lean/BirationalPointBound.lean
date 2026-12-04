import IntrinsicPointBound
import OpenPointCount
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

namespace ProfiniteDomain.PointBounds

open scoped nonZeroDivisors

/-- A principal boundary cut by a non-zero-divisor has a fixed point-count bound
one power below the dimension of the ambient algebra. -/
theorem principalBoundary_bound (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (a : A) (ha : a ∈ A⁰) (d : ℕ)
    (hd : ringKrullDim A = (d : WithBot ℕ∞) + 1) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card ((A ⧸ Ideal.span {a}) →ₐ[k] K) ≤ C * Nat.card K ^ d := by
  let D := A ⧸ Ideal.span {a}
  rcases subsingleton_or_nontrivial D with htriv | hn
  · let : Subsingleton D := htriv
    refine ⟨0, ?_⟩
    intro K _ _ _
    let : IsEmpty (D →ₐ[k] K) := ⟨fun f => zero_ne_one
      (by simpa only [map_zero, map_one] using
        (congrArg f (Subsingleton.elim (0 : D) 1)) : (0 : K) = 1)⟩
    change Nat.card (D →ₐ[k] K) ≤ 0 * Nat.card K ^ d
    simp
  · let : Nontrivial D := hn
    obtain ⟨e, C, he, bound⟩ := intrinsic_point_bound k D
    have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha
    change ringKrullDim D + 1 ≤ ringKrullDim A at hdrop
    rw [he, hd] at hdrop
    have hnat : e + 1 ≤ d + 1 := by exact_mod_cast hdrop
    refine ⟨C, ?_⟩
    intro K _ _ _
    exact (bound K).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right Nat.card_pos (Nat.succ_le_succ_iff.mp hnat)))

private def pointsCongr {k A B K : Type*} [CommRing k] [CommRing A] [CommRing B] [CommRing K]
    [Algebra k A] [Algebra k B] [Algebra k K] (e : A ≃ₐ[k] B) :
    (A →ₐ[k] K) ≃ (B →ₐ[k] K) where
  toFun f := f.comp e.symm.toAlgHom
  invFun f := f.comp e.toAlgHom
  left_inv f := AlgHom.ext fun x => by simp
  right_inv f := AlgHom.ext fun x => by simp

/-- If two d+1 dimensional algebras have isomorphic principal opens with
regular defining parameters, their point counts differ by O(q^d), with one
constant for every finite extension of k. -/
theorem common_principal_open_point_bound (k A B : Type*) [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (a : A) (b : B) (ha : a ∈ A⁰) (hb : b ∈ B⁰) (d : ℕ)
    (da : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (db : ringKrullDim B = (d : WithBot ℕ∞) + 1)
    (e : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K],
      Nat.card (A →ₐ[k] K) ≤ Nat.card (B →ₐ[k] K) + C * Nat.card K ^ d ∧
      Nat.card (B →ₐ[k] K) ≤ Nat.card (A →ₐ[k] K) + C * Nat.card K ^ d := by
  obtain ⟨c, hc⟩ := principalBoundary_bound k A a ha d da
  obtain ⟨c', hc'⟩ := principalBoundary_bound k B b hb d db
  refine ⟨max c c', ?_⟩
  intro K _ _ _
  have hopen := Nat.card_congr (pointsCongr (K := K) e)
  have hleft := point_count_open_add_closed (k := k) (K := K) a
  have hright := point_count_open_add_closed (k := k) (K := K) b
  have lc := (hc K).trans (Nat.mul_le_mul_right _ (le_max_left c c'))
  have rc := (hc' K).trans (Nat.mul_le_mul_right _ (le_max_right c c'))
  exact ⟨by omega, by omega⟩

end ProfiniteDomain.PointBounds
