import FiveGlobalOrbitNorm
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.ClassGroup.Basic

open Polynomial IsDedekindDomain
open scoped nonZeroDivisors

namespace BealCM.FiveFibre

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- The geometric degree on affine divisors is the sum of the finitely many
height-one valuations. Over an algebraically closed constant field each residue
degree is one. -/
noncomputable def finiteDivisorDegree :
    (FractionalIdeal R⁰ (FractionRing R))ˣ →* Multiplicative ℤ where
  toFun I := Multiplicative.ofAdd (∑ᶠ v : HeightOneSpectrum R,
    FractionalIdeal.count (FractionRing R) v I)
  map_one' := by
    change (∑ᶠ v : HeightOneSpectrum R,
      FractionalIdeal.count (FractionRing R) v (1 : FractionalIdeal R⁰ (FractionRing R)))=0
    simp [FractionalIdeal.count_one]
  map_mul' I J := by
    change (∑ᶠ v : HeightOneSpectrum R, FractionalIdeal.count (FractionRing R) v
      ((I : FractionalIdeal R⁰ (FractionRing R))*(J : FractionalIdeal R⁰ (FractionRing R))))=_
    simp only [FractionalIdeal.count_mul _ _ I.ne_zero J.ne_zero]
    apply finsum_add_distrib
    · simpa [Function.HasFiniteSupport,Function.support,Filter.eventually_cofinite]
        using FractionalIdeal.finite_factors (K:=FractionRing R) (I : FractionalIdeal R⁰ (FractionRing R))
    · simpa [Function.HasFiniteSupport,Function.support,Filter.eventually_cofinite]
        using FractionalIdeal.finite_factors (K:=FractionRing R) (J : FractionalIdeal R⁰ (FractionRing R))

noncomputable def integralDivisorDegree : (Ideal R)⁰ →* Multiplicative ℤ :=
  (finiteDivisorDegree (R:=R)).comp (FractionalIdeal.mk0 (FractionRing R))

theorem point_degree_one (w : HeightOneSpectrum R) :
    (integralDivisorDegree ⟨w.asIdeal,mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩).toAdd=1 := by
  classical
  change (∑ᶠ v : HeightOneSpectrum R, FractionalIdeal.count (FractionRing R) v
    (w.asIdeal : FractionalIdeal R⁰ (FractionRing R)))=1
  rw [finsum_eq_single _ w (fun v hv => FractionalIdeal.count_maximal_coprime _ _ hv.symm)]
  exact FractionalIdeal.count_self _ _

/-- The sum of the affine divisor's geometric coefficients is exactly the
multiset factor count used in the two-chart principal-divisor calculation. -/
theorem integral_degree_is_factor_count (I : (Ideal R)⁰) :
    (integralDivisorDegree I).toAdd =
      (UniqueFactorizationMonoid.normalizedFactors (I : Ideal R)).card := by
  classical
  have hI : (I:Ideal R)≠0 := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  let l := UniqueFactorizationMonoid.normalizedFactors (I:Ideal R)
  have fam (s : Multiset (Ideal R)) (hn : ∀ P∈s,P≠0 ∧ P.IsPrime) :
      ∃ J : (Ideal R)⁰, (J:Ideal R)=s.prod ∧ (integralDivisorDegree J).toAdd=s.card := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | cons P s ih =>
      obtain ⟨h₀,hP⟩ := hn P (by simp)
      let w : HeightOneSpectrum R := ⟨P,hP,h₀⟩
      obtain ⟨J,hJ,dJ⟩ := ih (fun p hp => hn p (by simp [hp]))
      let U : (Ideal R)⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero h₀⟩
      have dU : (integralDivisorDegree U).toAdd=1 := point_degree_one w
      refine ⟨U*J,by simp [U,hJ],?_⟩
      simp only [map_mul,Multiplicative.toAdd_mul,dU,dJ,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      omega
  obtain ⟨J,hJ,hdeg⟩ := fam l (by
    intro P hP
    obtain ⟨pr,hle⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hP
    exact ⟨fun he => hI (le_bot_iff.mp (he ▸ hle)),pr⟩)
  have eq : J=I := Subtype.ext (hJ.trans (Ideal.prod_normalizedFactors_eq_self hI))
  simpa [eq,l] using hdeg

#print axioms point_degree_one
#print axioms integral_degree_is_factor_count
end BealCM.FiveFibre
