import FinitePlaneTransfer
import PrimeRootExistence

namespace Erdos132.PrimeFieldPlanarTransfer

open Polynomial
noncomputable section

/-- Every finite real planar squared-distance profile occurs over actual
prime fields of unbounded characteristic. Unlike the algebraic-closure
result, the ambient coordinate field has prime order, not a prime power
of unspecified degree. This is a one-way reduction and does not preserve
real inequalities between distinct labels. -/
theorem arbitrarily_large_prime_profile {V : Type} [Fintype V]
    (P : V → Fin 2 → ℝ) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ Q : V → Fin 2 → ZMod p,
      (∀ i j k l, FinitePlaneTransfer.sq Q i j = FinitePlaneTransfer.sq Q k l ↔
        FinitePlaneTransfer.sq P i j = FinitePlaneTransfer.sq P k l) ∧
      (∀ i j, FinitePlaneTransfer.sq Q i j = 0 ↔ FinitePlaneTransfer.sq P i j = 0) ∧
      (Function.Injective P → Function.Injective Q) := by
  obtain ⟨θ,hθ,N,T,hT⟩ := FinitePlaneTransfer.eventual_planar_profile P
  obtain ⟨p,hp,hprime,z,hz⟩ :=
    PrimeRootExistence.integral_generator_prime_root θ hθ (max B T)
  letI : Fact p.Prime := ⟨hprime⟩
  let ev : ℤ[X] →+* ZMod p := (aeval z).toRingHom
  have hsmall : ∀ d : ℤ, d ≠ 0 → d.natAbs < T → ev (C d) ≠ 0 := by
    intro d hd hdt
    change aeval z (C d) ≠ 0
    rw [Polynomial.aeval_C]
    exact FiniteFieldProfile.small_cast_ne_zero p (ZMod p) d hd
      (lt_trans hdt (lt_of_le_of_lt (le_max_right B T) hp))
  refine ⟨p,lt_of_le_of_lt (le_max_left B T) hp,hprime,fun i k => ev (N (i,k)),?_⟩
  exact hT (ZMod p) ev hz hsmall

/-- A single prime can simultaneously preserve every member of a finite
family of profiles. Encoding the disjoint union also preserves equality
between distances arising in distinct family members. -/
theorem simultaneous_prime_profiles {I V : Type} [Fintype I] [Fintype V]
    (P : I → V → Fin 2 → ℝ) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ Q : I → V → Fin 2 → ZMod p,
      ∀ a b : I, ∀ i j k l : V,
        FinitePlaneTransfer.sq (Q a) i j = FinitePlaneTransfer.sq (Q b) k l ↔
          FinitePlaneTransfer.sq (P a) i j = FinitePlaneTransfer.sq (P b) k l := by
  obtain ⟨p,hp,hprime,U,hU,_,_⟩ := arbitrarily_large_prime_profile
    (fun w : I × V => P w.1 w.2) B
  refine ⟨p,hp,hprime,fun a i => U (a,i),?_⟩
  intro a b i j k l
  exact hU (a,i) (a,j) (b,k) (b,l)

end
end Erdos132.PrimeFieldPlanarTransfer

#print axioms Erdos132.PrimeFieldPlanarTransfer.arbitrarily_large_prime_profile
#print axioms Erdos132.PrimeFieldPlanarTransfer.simultaneous_prime_profiles
