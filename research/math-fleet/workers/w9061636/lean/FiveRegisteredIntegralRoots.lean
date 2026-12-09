import FiveBinaryField
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.Polynomial.Roots

open Polynomial
namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def constantHom {R : Type*} [CommRing R] (a : R) : R→+*BinaryRing a :=
  (kummerMap a).comp ((cycloMap a).comp (baseMap R))
@[simp] theorem constantHom_apply {R : Type*} [CommRing R] (a x : R) :
    constantHom a x=constant a x := rfl

def cycloResidue : Cyclo ℤ_[5]→+*ZMod 5 :=
  AdjoinRoot.lift PadicInt.toZMod 1 (by norm_num [fifthCycloPoly])
@[simp] theorem cycloResidue_zeta : cycloResidue (zeta ℤ_[5])=1 := AdjoinRoot.lift_root _
@[simp] theorem cycloResidue_base (x : ℤ_[5]) : cycloResidue (baseMap ℤ_[5] x)=PadicInt.toZMod x :=
  AdjoinRoot.lift_of _

def kummerResidue (a : ℤ_[5]) : KummerRing a→+*ZMod 5 :=
  radicalMap 5 (baseMap ℤ_[5] a) cycloResidue (PadicInt.toZMod a) (by simp [ZMod.pow_card])
@[simp] theorem kummerResidue_base (a : ℤ_[5]) (v : Cyclo ℤ_[5]) :
    kummerResidue a (cycloMap a v)=cycloResidue v := radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem kummerResidue_beta (a : ℤ_[5]) :
    kummerResidue a (beta a)=PadicInt.toZMod a := radicalMap_generator _ _ _ _ _

def residue (a : ℤ_[5]) : BinaryRing a→+*ZMod 5 :=
  radicalMap 2 (zetaK a-1) (kummerResidue a) 0 (by simp [zetaK])
@[simp] theorem residue_base (a : ℤ_[5]) (v : KummerRing a) :
    residue a (kummerMap a v)=kummerResidue a v := radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem residue_constant (a x : ℤ_[5]) : residue a (constant a x)=PadicInt.toZMod x := by simp [constant]
@[simp] theorem residue_beta (a : ℤ_[5]) : residue a (betaB a)=PadicInt.toZMod a := by simp [betaB]
@[simp] theorem residue_zeta (a : ℤ_[5]) : residue a (zetaB a)=1 := (geometric_residue a (residue a)).1
@[simp] theorem residue_eta (a : ℤ_[5]) : residue a (eta a)=0 := (geometric_residue a (residue a)).2
@[simp] theorem betaB_fifth {R : Type*} [CommRing R] (a : R) : (betaB a)^5=constant a a := by
  rw [betaB,←map_pow,beta_fifth]; rfl

theorem registered_five_ne_zero (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    (5:BinaryRing (-12*(y:ℤ_[5])))≠0 := by
  let a := -12*(y:ℤ_[5])
  let f := algebraMap ℤ_[5] ℚ_[5]
  let L := BinaryRing (f a)
  haveI : IsDomain L := by simpa [L,f,a] using (registered_generic_fibre y hc).1
  have hf : (5:L)≠0 := by
    have h := (algebraMap ℚ_[5] L).injective.ne (by norm_num : (5:ℚ_[5])≠0)
    simpa only [map_ofNat,map_zero] using h
  intro he
  apply hf
  simpa only [map_ofNat,map_zero] using congrArg (mapBinary f a) he

theorem registered_zeta_ne_one (y : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    zetaB (-12*(y:ℤ_[5]))≠1 := by
  let a := -12*(y:ℤ_[5])
  have H := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum ℤ_[5])
  simp only [map_add,map_pow,map_one,map_zero,RingHom.comp_apply] at H
  change (zetaB a)^4+(zetaB a)^3+(zetaB a)^2+zetaB a+1=0 at H
  intro hz
  have hζ : zetaB a=1 := hz
  rw [hζ] at H
  apply registered_five_ne_zero y hc
  linear_combination H

/-- Nonzero monic polynomials with precisely degree-many distinct given
roots are the product of their indexed linear factors, over any domain. -/
theorem factor_at_distinct_roots {S ι : Type*} [CommRing S] [IsDomain S] [Fintype ι]
    (P : S[X]) (hm : P.Monic) (r : ι→S) (inj : Function.Injective r)
    (he : ∀j,P.eval (r j)=0) (hd : P.natDegree=Fintype.card ι) :
    P=∏ j:ι,X-C (r j) := by
  classical
  let e : ι↪S := ⟨r,inj⟩
  let U := Finset.univ.map e
  have hr : P.roots=U.val := roots_eq_of_natDegree_le_card_of_ne_zero
    (by intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hx; exact he j)
    (by simp [U,hd]) hm.ne_zero
  have c : P.roots.card=P.natDegree := by simp [hr,U,hd]
  have hP := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm c
  rw [hr] at hP
  change U.prod (fun a=>X-C a)=P at hP
  simpa [U,e] using hP.symm

/-- The registered signed data now yields genuine integral roots in one
specific domain with a specified F₅-residue map and canonical scales. -/
theorem registered_matched_roots (y k : ℤ) (hc : y^4%25=11 ∨ y^4%25=21) :
    let a := -12*(y:ℤ_[5])
    let b := betaB a
    let z := zetaB a
    let u := constant a (k:ℤ_[5])
    ∃ r D : Fin 5→BinaryRing a, Function.Injective r ∧
      (∀j,r j^6+50*u*r j^3-constant a a*r j+125*u^2=0) ∧
      (∀j,(5:BinaryRing a)∣r j-b*z^j.val) ∧
      (∀j,(z-1)*D j=r j-r 0) ∧ (∀j,residue a (D j)=residue a b*(j.val:ZMod 5)) := by
  let a := -12*(y:ℤ_[5])
  haveI : IsDomain (BinaryRing a) := registered_integral_domain y hc
  haveI := binary_complete a
  have hunit : IsUnit a := by simpa [a] using BealCM.registered_parameter_unit y hc
  have hz := congrArg ((kummerMap a).comp (cycloMap a)) (zeta_sum ℤ_[5])
  simp only [map_add,map_pow,map_one,map_zero,RingHom.comp_apply] at hz
  exact simultaneous_frey_roots (residue a) (zetaB a) (betaB a) (constant a a)
    (constant a (k:ℤ_[5])) (hunit.map (constantHom a)) (betaB_fifth a) hz (residue_zeta a)
    (registered_zeta_ne_one y hc)

#print axioms registered_matched_roots
#print axioms factor_at_distinct_roots
end
end BealCM.FiveFibre.IntegralTower
