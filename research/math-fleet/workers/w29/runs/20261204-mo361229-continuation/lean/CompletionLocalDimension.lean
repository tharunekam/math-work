module

public import LocalParameterCover

@[expose] public section

namespace ProfiniteDomain.Components

open IsLocalRing

/-- Parameter covers in a noetherian local ring and in its completion have the
same possible sizes. Only the finite quotients and Nakayama are used. -/
theorem parameterCover_adicCompletion_iff (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    ParameterCover (AdicCompletion (maximalIdeal A) A) n ↔ ParameterCover A n := by
  let f := algebraMap A (AdicCompletion (maximalIdeal A) A)
  have hm : (maximalIdeal A).map f = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  constructor
  · apply ParameterCover.descend f hm
    intro k
    refine ⟨(AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom, ?_⟩
    ext x
    exact (AdicCompletion.evalₐ (maximalIdeal A) k).commutes x
  · exact ParameterCover.map f hm

private theorem height_le_of_completionEquiv (C D : Type*) [CommRing C] [CommRing D] [IsLocalRing C] [IsLocalRing D]
    [IsNoetherianRing C] [IsNoetherianRing D]
    (g : AdicCompletion (maximalIdeal C) C ≃+* AdicCompletion (maximalIdeal D) D) :
    (maximalIdeal D).height ≤ (maximalIdeal C).height := by
  let n := (maximalIdeal C).height.toNat
  have hn : (n : ℕ∞) = (maximalIdeal C).height :=
    ENat.natCast_toNat_eq_self.mpr (Ideal.height_ne_top Ideal.IsPrime.ne_top')
  rw [← hn, ← parameterCover_iff_height_le]
  apply (parameterCover_adicCompletion_iff D n).mp
  apply ParameterCover.map g.toRingHom
  · exact eq_maximalIdeal (Ideal.map_isMaximal_of_equiv g)
  · apply (parameterCover_adicCompletion_iff C n).mpr
    exact (parameterCover_iff_height_le C n).mpr hn.ge

/-- An isomorphism of completions of noetherian local rings preserves the
Krull dimensions of the original rings. -/
theorem localDimension_eq_of_completionEquiv (A B : Type*) [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B) :
    ringKrullDim A = ringKrullDim B := by
  have h : (maximalIdeal A).height = (maximalIdeal B).height :=
    le_antisymm (height_le_of_completionEquiv B A e.symm) (height_le_of_completionEquiv A B e)
  rw [← maximalIdeal_height_eq_ringKrullDim (R := A), ← maximalIdeal_height_eq_ringKrullDim (R := B), h]

end ProfiniteDomain.Components
