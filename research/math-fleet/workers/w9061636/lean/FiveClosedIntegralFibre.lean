import FiveRegisteredIntegralRoots
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Modulo five, η has nilpotence exponent at most eight and β−a
has nilpotence exponent at most five. These are integral identities,
independent of field-valued point tests. -/
theorem closed_fibre_nilpotents (a : ZMod 5) :
    (eta a)^8=0 ∧ (betaB a-constant a a)^5=0 := by
  have hz := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum (ZMod 5))
  simp only [map_add,map_pow,map_one,map_zero,RingHom.comp_apply] at hz
  change (zetaB a)^4+(zetaB a)^3+(zetaB a)^2+zetaB a+1=0 at hz
  have hc : (5:BinaryRing a)=0 := by
    have H := congrArg (constantHom a) (by decide : (5:ZMod 5)=0)
    simpa only [map_ofNat,map_zero] using H
  constructor
  · calc (eta a)^8=((eta a)^2)^4 := by ring
         _=(zetaB a-1)^4 := by rw [eta_square]
         _=0 := by linear_combination hz+(-(zetaB a)^3+(zetaB a)^2-zetaB a)*hc
  · have hb := betaB_fifth a
    have hp : (constant a a)^5=constant a a := by
      change (constantHom a a)^5=constantHom a a
      rw [←map_pow,ZMod.pow_card]
    linear_combination hb-hp+
      (-(betaB a)^4*constant a a+2*(betaB a)^3*(constant a a)^2-
        2*(betaB a)^2*(constant a a)^3+betaB a*(constant a a)^4)*hc

/-- Every map from the closed-fibre algebra into a reduced domain factors
through its constants. Consequently it has exactly one geometric point. -/
theorem closed_fibre_hom_ext (a : ZMod 5) {S : Type*} [CommRing S] [IsDomain S]
    (f g : BinaryRing a→+*S) (base : ∀x,f (constant a x)=g (constant a x)) : f=g := by
  have ⟨hη,hβ⟩ := closed_fibre_nilpotents a
  have eta_zero (h : BinaryRing a→+*S) : h (eta a)=0 := by
    have H := congrArg h hη
    simp only [map_pow,map_zero] at H
    exact pow_eq_zero H
  have beta_eq (h : BinaryRing a→+*S) : h (betaB a)=h (constant a a) := by
    have H := congrArg h hβ
    simp only [map_pow,map_sub,map_zero] at H
    exact sub_eq_zero.mp (pow_eq_zero H)
  have zeta_one (h : BinaryRing a→+*S) : h (zetaB a)=1 := by
    have H := congrArg h (eta_square a)
    simp only [map_pow,map_sub,map_one,eta_zero,zero_pow (by decide : 2≠0)] at H
    exact sub_eq_zero.mp H.symm
  exact binary_ext a base ((zeta_one f).trans (zeta_one g).symm)
    ((beta_eq f).trans ((base a).trans (beta_eq g).symm)) ((eta_zero f).trans (eta_zero g).symm)

#print axioms closed_fibre_nilpotents
#print axioms closed_fibre_hom_ext
end
end BealCM.FiveFibre.IntegralTower
