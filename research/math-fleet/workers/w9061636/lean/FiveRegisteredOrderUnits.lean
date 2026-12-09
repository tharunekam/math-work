import FiveRegisteredUniformizer
import FiveNormalizationResidue
import Mathlib.RingTheory.Ideal.Maximal

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Already on the original order, the F₅ reduction detects units.
The normalized ring is not needed to invert nonzero residue labels. -/
theorem registered_unit_of_residue (y:ℤ) (hc:y^4%25=11 ∨ y^4%25=21)
    (x:BinaryRing (-12*(y:ℤ_[5]))) (hx:residue _ x≠0) : IsUnit x := by
  let a := -12*(y:ℤ_[5])
  let R := BinaryRing a
  haveI : IsDomain R := registered_integral_domain y hc
  haveI := binary_complete a
  by_contra h
  obtain ⟨M,hM,le⟩ := Ideal.exists_le_maximal (Ideal.span ({x}:Set R)) (Ideal.span_singleton_ne_top h)
  haveI : M.IsMaximal := hM
  letI := Ideal.Quotient.field M
  let q := Ideal.Quotient.mk M
  have hj : (5:R)∈(⊥:Ideal R).jacobson :=
    IsAdicComplete.le_jacobson_bot (Ideal.span ({5}:Set R)) (Ideal.subset_span (by simp))
  have q5 : (5:R ⧸ M)=0 := by
    have H := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.mem_sInf.mp hj) ⟨bot_le,hM⟩)
    simpa only [map_ofNat] using H
  obtain ⟨u,v,hu,hv⟩ := registered_radical_units y hc
  have hD : q (betaB a-constant a a)=0 := by
    apply pow_eq_zero (n:=5)
    simpa only [map_pow,map_mul,map_ofNat,q5,zero_mul] using congrArg q hu
  have hE : q (eta a)=0 := by
    apply pow_eq_zero (n:=8)
    simpa only [map_pow,map_mul,map_ofNat,q5,zero_mul] using congrArg q hv
  have H := DFunLike.congr_fun (binary_scalar_image a q q5 hD hE) x
  have z : q x=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (le (Ideal.subset_span rfl))
  apply hx
  apply (primeScalar q5).injective
  exact H.symm.trans (z.trans (map_zero _).symm)

#print axioms registered_unit_of_residue
end
end BealCM.FiveFibre.IntegralTower
