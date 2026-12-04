import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Basic

namespace ProfiniteDomain.PointBounds

/-- An injective integral algebra map preserves absolute Krull dimension by
incomparability, going up, and lying over. No domain hypothesis is needed. -/
theorem ringKrullDim_eq_of_injective_integral (B A : Type*) [CommRing B] [CommRing A]
    [Algebra B A] [Algebra.IsIntegral B A] (inj : Function.Injective (algebraMap B A)) :
    ringKrullDim A = ringKrullDim B := by
  let f := PrimeSpectrum.comap (algebraMap B A)
  have hstrict : StrictMono f := fun _ _ h => Ideal.IsIntegral.comap_lt_comap h
  have onto : Function.Surjective f := by
    intro b
    have hk : RingHom.ker (algebraMap B A) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp inj
    obtain ⟨Q, _, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral b.asIdeal (⊥ : Ideal A)
        (by rw [← RingHom.ker_eq_comap_bot, hk]; exact bot_le)
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext_iff.mpr hcomap⟩
  have lift : ∀ a : PrimeSpectrum A, ∀ b : PrimeSpectrum B,
      f a < b → ∃ a' : PrimeSpectrum A, a < a' ∧ f a' = b := by
    intro a b hab
    obtain ⟨Q, haQ, hQ, hcomap⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    let q : PrimeSpectrum A := ⟨Q, hQ⟩
    have hq : f q = b := PrimeSpectrum.ext_iff.mpr hcomap
    refine ⟨q, lt_of_le_of_ne haQ ?_, hq⟩
    exact fun heq => hab.ne ((congrArg f heq).trans hq)
  change Order.krullDim (PrimeSpectrum A) = Order.krullDim (PrimeSpectrum B)
  apply le_antisymm (Order.krullDim_le_of_strictMono f hstrict)
  rw [Order.krullDim_eq_iSup_coheight (α := PrimeSpectrum B)]
  apply iSup_le
  intro b
  obtain ⟨a, rfl⟩ := onto b
  rw [← Order.coheight_eq_of_strictMono f hstrict lift a]
  exact Order.coheight_le_krullDim a

end ProfiniteDomain.PointBounds
