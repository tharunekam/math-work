import ArbitraryAlgebraicProfile
import IntegralCoordinateProfile

namespace Erdos132.AnchoredIntegralProfile

open IntegralCoordinateProfile

/-- Realize an arbitrary finite ordered squared-distance profile by algebraic
integer coordinates. No restriction on the original coordinates is assumed. -/
theorem realize_integral {V : Type*} [Fintype V] (P : V → Fin 2 → ℝ) :
    ∃ Q : V → Fin 2 → ℝ,
      (∀ i k, IsIntegral ℤ (Q i k)) ∧
      (∀ i j k l, (sq Q i j < sq Q k l ↔ sq P i j < sq P k l) ∧
        (sq Q i j = sq Q k l ↔ sq P i j = sq P k l)) ∧
      (∀ i j, sq Q i j = 0 ↔ sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  obtain ⟨A,hA,hprof,hzero,hinj⟩ := ArbitraryAlgebraicProfile.realize P
  obtain ⟨Q,hQ,hprofQ,hzeroQ,hinjQ⟩ := integral_profile A hA
  refine ⟨Q,hQ,?_,?_,fun h => hinjQ (hinj h)⟩
  · intro i j k l
    have hh : (sq A i j < sq A k l ↔ sq P i j < sq P k l) ∧
        (sq A i j = sq A k l ↔ sq P i j = sq P k l) := hprof i j k l
    exact ⟨(hprofQ i j k l).1.trans hh.1,(hprofQ i j k l).2.trans hh.2⟩
  · intro i j
    have hh : sq A i j = 0 ↔ sq P i j = 0 := hzero i j
    exact (hzeroQ i j).trans hh

/-- Translation by the selected site is an exact isometry of squared lengths,
and subtraction preserves integrality of the coordinates. -/
theorem translate_to_origin {V : Type*} (Q : V → Fin 2 → ℝ) (a : V)
    (hQ : ∀ i k, IsIntegral ℤ (Q i k)) :
    ∃ Z : V → Fin 2 → ℝ,
      (∀ k, Z a k = 0) ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, sq Z i j = sq Q i j) ∧
      (Function.Injective Q → Function.Injective Z) := by
  let Z : V → Fin 2 → ℝ := fun i k => Q i k - Q a k
  refine ⟨Z,?_,fun i k => (hQ i k).sub (hQ a k),?_,?_⟩
  · intro k
    simp [Z]
  · intro i j
    unfold sq
    dsimp [Z]
    ring
  · intro h i j he
    apply h
    funext k
    have hk := congrFun he k
    change Q i k - Q a k = Q j k - Q a k at hk
    linarith

/-- An arbitrary finite configuration with a distinguished index has an
algebraic-integer realization rooted at the origin, with algebraic-integer
squared distances and exactly its original ordered distance profile. -/
theorem realize_at_origin {V : Type*} [Fintype V]
    (P : V → Fin 2 → ℝ) (a : V) :
    ∃ Z : V → Fin 2 → ℝ,
      (∀ k, Z a k = 0) ∧
      (∀ i k, IsIntegral ℤ (Z i k)) ∧
      (∀ i j, IsIntegral ℤ (sq Z i j)) ∧
      (∀ i j k l, (sq Z i j < sq Z k l ↔ sq P i j < sq P k l) ∧
        (sq Z i j = sq Z k l ↔ sq P i j = sq P k l)) ∧
      (∀ i j, sq Z i j = 0 ↔ sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Z) := by
  obtain ⟨Q,hQ,hprof,hzero,hinj⟩ := realize_integral P
  obtain ⟨Z,hZ,hInt,hIso,hInj⟩ := translate_to_origin Q a hQ
  refine ⟨Z,hZ,hInt,fun i j => integral_sq Z hInt i j,?_,?_,
    fun h => hInj (hinj h)⟩
  · intro i j k l
    simpa only [hIso] using hprof i j k l
  · intro i j
    simpa only [hIso] using hzero i j

end Erdos132.AnchoredIntegralProfile

#print axioms Erdos132.AnchoredIntegralProfile.realize_integral
#print axioms Erdos132.AnchoredIntegralProfile.translate_to_origin
#print axioms Erdos132.AnchoredIntegralProfile.realize_at_origin
