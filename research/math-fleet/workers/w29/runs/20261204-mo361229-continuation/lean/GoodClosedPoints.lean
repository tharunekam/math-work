import RegularIntegers
import FiniteTypeDecomposition
import Mathlib.RingTheory.Jacobson.Ring

namespace ProfiniteDomain.Reducedness

open OMA.S_mo_361229 ProfiniteDomain.Decomposition

/-- Reduced completed stalks on the complement of one regular element detect
reducedness of a Jacobson Noetherian ring, including nilpotents supported at closed points. -/
theorem reduced_of_closed_stalks_away {A : Type} [CommRing A] [IsNoetherianRing A]
    [IsJacobsonRing A] (d : A) (hd : Function.Injective (fun a : A ↦ d * a))
    (good : ∀ m : MaximalSpectrum A, d ∉ m.1 → IsReduced (Completed m)) : IsReduced A := by
  constructor
  intro x hx
  let ann : Ideal A :=
    { carrier := {a | a * x = 0}
      zero_mem' := zero_mul x
      add_mem' := by
        intro a b ha hb
        change a * x = 0 at ha
        change b * x = 0 at hb
        change (a + b) * x = 0
        rw [add_mul, ha, hb, zero_add]
      smul_mem' := by
        intro a b hb
        change b * x = 0 at hb
        change (a * b) * x = 0
        rw [mul_assoc, hb, mul_zero] }
  have jac : d ∈ ann.jacobson := by
    apply Ideal.mem_sInf.mpr
    rintro J ⟨hann, hmax⟩
    by_contra hdJ
    let m : MaximalSpectrum A := ⟨J, hmax⟩
    letI : IsReduced (Completed m) := good m hdJ
    let q := (algebraMap (Stalk m) (Completed m)).comp (algebraMap A (Stalk m))
    have hq : q x = 0 := (hx.map q).eq_zero
    have hloc : algebraMap A (Stalk m) x = 0 := by
      apply AdicCompletion.of_injective (maximal m) (Stalk m)
      rw [map_zero]
      change q x = 0
      exact hq
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff m.1.primeCompl (Stalk m) x).mp hloc
    exact s.2 (hann (show (s : A) ∈ ann from hs))
  rw [← Ideal.radical_eq_jacobson] at jac
  obtain ⟨k, hk⟩ := jac
  have powers (n : ℕ) : Function.Injective (fun a : A ↦ d ^ n * a) := by
    induction n with
    | zero => intro a b h; simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      intro a b h
      exact ih (hd (by simpa only [pow_succ', mul_assoc] using h))
  apply powers k
  simpa only [mul_zero] using (show d ^ k * x = 0 from hk)

/-- For finite-type integer algebras with isomorphic completions and first ring a
domain, analytic reducedness is needed only outside the divisors of one nonzero integer. -/
theorem reduced_of_source_stalks_away {R S : Type} [CommRing R] [CommRing S]
    [Algebra.FiniteType ℤ R] [Algebra.FiniteType ℤ S] [IsDomain R]
    (e : profCompl R ≃+* profCompl S) (d : ℤ) (hd : (d : R) ≠ 0)
    (good : ∀ m : MaximalSpectrum R, (d : R) ∉ m.1 → IsReduced (Completed m)) : IsReduced S := by
  letI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  letI : IsJacobsonRing ℤ := ProfiniteDomain.Arithmetic.int_isJacobsonRing
  letI : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := ℤ)
  obtain ⟨σ, hσ⟩ := exists_closedPointMatching e
  apply reduced_of_closed_stalks_away (d : S) (int_mul_injective_of_equiv e d hd)
  intro n hdn
  obtain ⟨m, rfl⟩ := σ.surjective n
  obtain ⟨⟨c⟩, ⟨k⟩⟩ := hσ m
  have hdm : (d : R) ∉ m.1 := by
    intro h
    apply hdn
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz := congrArg k (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    simpa only [map_intCast, map_zero] using hz
  letI : IsReduced (Completed m) := good m hdm
  exact isReduced_of_injective c.symm c.symm.injective

end ProfiniteDomain.Reducedness
