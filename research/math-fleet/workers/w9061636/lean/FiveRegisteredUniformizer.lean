import FiveIntegralUniformizer
import FiveRegisteredIntegralRoots

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The integer fifth-power defect divided by five is a five-adic unit,
using only the actual registered fourth-power alternatives modulo 25. -/
theorem registered_defect_unit (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    ∃ c : ℤ_[5],a^5-a=5*c ∧ IsUnit c := by
  obtain ⟨⟨m,hm⟩,h25⟩ := BealCM.shifted_constant_exact y hc
  have h5 : ¬(5:ℤ)∣m := by
    rintro ⟨n,hn⟩
    exact h25 ⟨n,by rw [hm,hn]; ring⟩
  refine ⟨(m:ℤ_[5]),?_,?_⟩
  · exact_mod_cast hm
  · by_contra h
    have hd := (PadicInt.norm_lt_one_iff_dvd (m:ℤ_[5])).mp (PadicInt.not_isUnit_iff.mp h)
    have H := (PadicInt.pow_p_dvd_int_iff (p:=5) 1 m).mp (by simpa using hd)
    exact h5 (by simpa using H)

/-- The original explicit integral order already contains the unit factors
of the two radical powers. This gives the units before adjoining π. -/
theorem registered_radical_units (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    ∃ u v : (BinaryRing a)ˣ,
      (betaB a-constant a a)^5=5*(u:BinaryRing a) ∧
      (eta a)^8=5*(v:BinaryRing a) := by
  let a := -12*(y:ℤ_[5])
  haveI := binary_complete a
  obtain ⟨c,HC,hcunit⟩ := registered_defect_unit y hc
  have hcA : (constant a a)^5-constant a a=5*constant a c := by
    simpa only [map_sub,map_pow,map_mul,map_ofNat,constantHom_apply] using
      congrArg (constantHom a) HC
  have Hζ := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum ℤ_[5])
  simp only [map_add,map_pow,map_one,map_zero,RingHom.comp_apply] at Hζ
  change (zetaB a)^4+(zetaB a)^3+(zetaB a)^2+zetaB a+1=0 at Hζ
  have E : (eta a)^2+1=zetaB a := by rw [eta_square]; ring
  exact Normalization.exact_radical_powers (constant a a) (betaB a) (eta a) (constant a c)
    (betaB_fifth a) hcA (hcunit.map (constantHom a)) (by rw [E]; exact Hζ)

/-- The concrete element in the fraction field of the integral tower whose
fortieth power is five times a unit of that very order. -/
theorem registered_uniformizer (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let f := algebraMap A (FractionRing A)
    let d := f (betaB a-constant a a)
    let e := f (eta a)
    let π := d^2/e^3
    ∃ u v : Aˣ, π^5*(f v)^2=e*(f u)^2 ∧
      π^8*(f v)^3=d*(f u)^3 ∧ π^40*(f v)^15=5*(f u)^16 := by
  let a := -12*(y:ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let f := algebraMap A (FractionRing A)
  obtain ⟨u,v,hu,hv⟩ := registered_radical_units y hc
  have h5 := (IsFractionRing.injective A (FractionRing A)).ne (registered_five_ne_zero y hc)
  have H5 : (5:FractionRing A)≠0 := by
    simpa only [map_ofNat,map_zero] using h5
  exact ⟨u,v,Normalization.uniformizer_equations 5 _ _ (f u) (f v)
    H5 (v.isUnit.map f).ne_zero
    (by simpa only [map_pow,map_mul,map_ofNat] using congrArg f hu)
    (by simpa only [map_pow,map_mul,map_ofNat] using congrArg f hv)⟩

#print axioms registered_defect_unit
#print axioms registered_radical_units
#print axioms registered_uniformizer
end
end BealCM.FiveFibre.IntegralTower
