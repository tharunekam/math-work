import ArbitraryAlgebraicProfile
import MonogenicProfile
import FiniteFieldProfile

namespace Erdos132.FinitePlaneTransfer

open Polynomial
noncomputable section

def sq {K V : Type*} [CommRing K] (P : V → Fin 2 → K) (i j : V) : K :=
  (P i 0 - P j 0)^2 + (P i 1 - P j 1)^2

/-- The zero label is detected by comparison with the diagonal even in
an isotropic field. Thus injectivity and absence of isotropic pairs are
consequences of the full equality profile, not assumptions on the field. -/
theorem zero_and_injective {K V : Type*} [Field K]
    (P : V → Fin 2 → ℝ) (Q : V → Fin 2 → K)
    (h : ∀ i j k l, sq Q i j = sq Q k l ↔ sq P i j = sq P k l) :
    (∀ i j, sq Q i j = 0 ↔ sq P i j = 0) ∧
    (Function.Injective P → Function.Injective Q) := by
  have hz (i j : V) : sq Q i j = 0 ↔ sq P i j = 0 := by
    simpa only [sq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      using h i j i i
  refine ⟨hz, ?_⟩
  intro hi i j hij
  apply hi
  have hq : sq Q i j = 0 := by rw [hij]; simp [sq]
  have hp := (hz i j).mp hq
  unfold sq at hp
  have h0 : P i 0 = P j 0 := by
    by_contra hn
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (P i 1 - P j 1)]
  have h1 : P i 1 = P j 1 := by
    by_contra hn
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    nlinarith [sq_nonneg (P i 0 - P j 0)]
  funext k
  fin_cases k <;> assumption

/-- A single algebraic presentation controls all good-characteristic
specializations of an arbitrary finite real planar configuration. The
threshold is allowed to depend on the configuration. This does NOT assert
a characteristic-uniform rare-distance estimate or preserve real order. -/
theorem eventual_planar_profile {V : Type} [Fintype V]
    (P : V → Fin 2 → ℝ) :
    ∃ θ : ℝ, IsIntegral ℤ θ ∧
      ∃ N : V × Fin 2 → ℤ[X], ∃ T : ℕ,
        ∀ (K : Type) [Field K] (ev : ℤ[X] →+* K),
          ev (minpoly ℤ θ) = 0 →
          (∀ d : ℤ, d ≠ 0 → d.natAbs < T → ev (C d) ≠ 0) →
          let Q : V → Fin 2 → K := fun i k => ev (N (i,k))
          (∀ i j k l, sq Q i j = sq Q k l ↔ sq P i j = sq P k l) ∧
          (∀ i j, sq Q i j = 0 ↔ sq P i j = 0) ∧
          (Function.Injective P → Function.Injective Q) := by
  classical
  obtain ⟨A,hA,hprof,_,_⟩ := ArbitraryAlgebraicProfile.realize P
  obtain ⟨θ,hθ,N,c,hc,_,hD,_⟩ := MonogenicProfile.realize_mono_order A hA
  obtain ⟨T,hT⟩ := FiniteFieldProfile.profile_at_all_roots θ hθ (CoefficientProfile.dsq N)
  refine ⟨θ,hθ,N,T,?_⟩
  intro K _ ev hr hsmall
  dsimp only
  let Q : V → Fin 2 → K := fun i k => ev (N (i,k))
  have hs (i j : V) : ev (CoefficientProfile.dsq N (i,j)) = sq Q i j := by
    simp only [CoefficientProfile.dsq,sq,Q,map_add,map_sub,map_pow]
  have h (i j k l : V) : sq Q i j = sq Q k l ↔ sq P i j = sq P k l := by
    rw [← hs i j, ← hs k l, hT K ev hr hsmall (i,j) (k,l),hD,hD]
    constructor
    · intro he
      have ha := mul_left_cancel₀ (pow_ne_zero 2 hc) he
      exact (hprof i j k l).2.mp ha
    · intro he
      have ha : IntegralCoordinateProfile.sq A i j =
          IntegralCoordinateProfile.sq A k l := (hprof i j k l).2.mpr he
      rw [ha]
  exact ⟨h,zero_and_injective P Q h⟩

end
end Erdos132.FinitePlaneTransfer

#print axioms Erdos132.FinitePlaneTransfer.zero_and_injective
#print axioms Erdos132.FinitePlaneTransfer.eventual_planar_profile
