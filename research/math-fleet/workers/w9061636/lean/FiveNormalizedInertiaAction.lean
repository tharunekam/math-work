import FiveRegisteredNormalizedOrder
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace BealCM.FiveFibre.Normalization
noncomputable section

/-- A finite normal intermediate order in this fraction field is exactly
the integral closure; this is an equality of the concrete subalgebras. -/
theorem normalized_eq_integralClosure {R F : Type*} [CommRing R] [Field F]
    [Algebra R F] (S:Subalgebra R F) [Module.Finite R S] [IsFractionRing S F]
    [IsIntegrallyClosed S] : S=integralClosure R F := by
  ext x
  constructor
  · exact (Subalgebra.isIntegral_iff S).mp inferInstance x
  · intro hx
    exact Subring.isIntegrallyClosed_iff.mp (inferInstance : IsIntegrallyClosed S)
      (IsIntegral.tower_top (A:=S) (show IsIntegral R x from hx))

variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F] [IsFractionRing R F]
  (S:Subalgebra R F) (H:S=integralClosure R F)

private theorem continued_mem (σ:R≃+*R) {x:F} (hx:x∈S) :
    IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ x∈S := by
  rw [H] at hx ⊢
  let g := IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ
  apply IsIntegral.map_of_comp_eq σ.toRingHom g.toRingHom _ hx
  ext r
  exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap σ r).symm

/-- Every automorphism of the original order uniquely extends on fractions
and restricts back to the explicitly normalized order. -/
def continueAutomorphism (σ:R≃+*R) : S≃+*S where
  toFun x := ⟨IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ x,
    continued_mem S H σ x.property⟩
  invFun x := ⟨IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ.symm x,
    continued_mem S H σ.symm x.property⟩
  left_inv x := Subtype.ext <| (IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ).symm_apply_apply x
  right_inv x := Subtype.ext <| (IsFractionRing.ringEquivOfRingEquiv (K:=F) (L:=F) σ).apply_symm_apply x
  map_mul' x y := Subtype.ext <| map_mul _ _ _
  map_add' x y := Subtype.ext <| map_add _ _ _

/-- The continuation is a group homomorphism: all inertia word relations
therefore persist on the normalized integral base. -/
def continueAction : (R≃+*R)→*(S≃+*S) where
  toFun := continueAutomorphism S H
  map_one' := by
    apply RingEquiv.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_one (IsFractionRing.ringEquivOfRingEquivHom R F)) x.val
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    apply Subtype.ext
    exact DFunLike.congr_fun (map_mul (IsFractionRing.ringEquivOfRingEquivHom R F) σ τ) x.val

#print axioms normalized_eq_integralClosure
#print axioms continueAction
end
end BealCM.FiveFibre.Normalization

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The normalized inertia action is a genuine ring action, with TQT=Q
on the same valuation ring that carries the two good-reduction charts. -/
theorem registered_normalization_action (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21)
    (i:ℤ_[5]) (hi:i^2= -1) :
    let a := -12*(y:ℤ_[5])
    let A := BinaryRing a
    letI : IsDomain A := registered_integral_domain y hc
    let F := FractionRing A
    let f := algebraMap A F
    let π := (f (betaB a-constant a a))^2/(f (eta a))^3
    let S := Algebra.adjoin A ({π}:Set F)
    S=integralClosure A F ∧ ∃ T Q:S≃+*S,
      T*Q*T=Q ∧ (∀x:A,T (algebraMap A S x)=algebraMap A S (binaryWild a x)) ∧
      (∀x:A,Q (algebraMap A S x)=algebraMap A S (binaryTame a i hi x)) := by
  let a := -12*(y:ℤ_[5])
  let A := BinaryRing a
  haveI : IsDomain A := registered_integral_domain y hc
  let F := FractionRing A
  let f := algebraMap A F
  let π := (f (betaB a-constant a a))^2/(f (eta a))^3
  let S := Algebra.adjoin A ({π}:Set F)
  obtain ⟨hD,hF,hfin⟩ := registered_normalized_order y hc
  haveI : IsDiscreteValuationRing S := hD
  haveI : IsFractionRing S F := hF
  haveI : Module.Finite A S := hfin
  have H := Normalization.normalized_eq_integralClosure S
  let G := Normalization.continueAction S H
  let t := wildAutomorphism a
  let q := tameAutomorphism a i hi
  have W : t*q*t=q := by
    apply RingEquiv.ext
    intro x
    exact DFunLike.congr_fun (binary_reversal a i hi) x
  refine ⟨H,G t,G q,?_,?_,?_⟩
  · rw [←map_mul,←map_mul,W]
  · intro x
    apply Subtype.ext
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap t x
  · intro x
    apply Subtype.ext
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap q x

#print axioms registered_normalization_action
end
end BealCM.FiveFibre.IntegralTower
