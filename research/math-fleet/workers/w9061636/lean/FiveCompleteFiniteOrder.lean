import FiveCompleteFreeModule
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.StdBasis

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- Finite modules over a complete noetherian ring are complete. A finite
free cover gives the existence of limits; separation is Krull intersection. -/
theorem complete_finite_module {R M:Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I:Ideal R)
    [IsAdicComplete I R] : IsAdicComplete I M := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin' R M
  haveI := BealCM.complete_of_coordinate_basis I (Pi.basisFun R (Fin n))
  haveI : IsHausdorff I M := IsHausdorff.of_le_jacobson I M (IsAdicComplete.le_jacobson_bot I)
  apply AdicCompletion.of_bijective_iff.mp
  refine ⟨AdicCompletion.of_injective_iff.mpr inferInstance,?_⟩
  intro x
  obtain ⟨y,hy⟩ := AdicCompletion.map_surjective I hg x
  obtain ⟨t,rfl⟩ := (AdicCompletion.of_bijective I (Fin n→R)).2 y
  exact ⟨g t,(AdicCompletion.map_of I g t).symm.trans hy⟩

/-- Changing the uniformizer by a positive integral power leaves the
adic completeness of a module unchanged. -/
theorem complete_of_power {R M:Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I:Ideal R) (N:ℕ) (hN:0<N) [IsAdicComplete (I^N) M] : IsAdicComplete I M where
  haus' x hx := by
    apply (inferInstance : IsHausdorff (I^N) M).haus x
    intro n
    simpa only [←pow_mul] using hx (N*n)
  prec' f hf := by
    have hC : ∀{j k:ℕ},j≤k→f (N*j) ≡ f (N*k) [SMOD (((I^N)^j) • ⊤:Submodule R M)] := by
      intro j k h
      simpa only [←pow_mul] using hf (Nat.mul_le_mul_left N h)
    obtain ⟨x,hx⟩ := (inferInstance : IsPrecomplete (I^N) M).prec hC
    refine ⟨x,fun n=>?_⟩
    have hn : n≤N*n := by simpa using Nat.mul_le_mul_right n hN
    apply (hf hn).trans
    apply SModEq.mono (Submodule.smul_mono_left (Ideal.pow_le_pow_right hn))
    simpa only [←pow_mul] using hx n

#print axioms complete_finite_module
#print axioms complete_of_power
end
end BealCM.FiveFibre.Normalization
