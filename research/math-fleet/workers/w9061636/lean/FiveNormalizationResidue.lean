import FiveRegisteredIntegralRoots
import Mathlib.Algebra.CharP.Basic

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The canonical scalar homomorphism is defined even before proving the
quotient nontrivial. -/
def primeScalar {S : Type*} [CommRing S] (h : (5:S)=0) : ZMod 5→+*S :=
  ZMod.castHom (m:=ringChar S) (ringChar.dvd (by simpa using h : ((5:ℕ):S)=0)) S

theorem padic_scalar_image {S : Type*} [CommRing S] (g:ℤ_[5]→+*S) (h : (5:S)=0)
    (x:ℤ_[5]) : g x=primeScalar h (PadicInt.toZMod x) := by
  let n := (PadicInt.toZMod x).val
  have H : (5:ℤ_[5])∣x-(n:ℤ_[5]) := by
    rw [←Ideal.mem_span_singleton,←PadicInt.maximalIdeal_eq_span_p]
    simpa [n,PadicInt.val_toZMod_eq_zmodRepr] using PadicInt.sub_zmodRepr_mem x
  obtain ⟨q,hq⟩ := H
  have z := congrArg g hq
  simp only [map_sub,map_natCast,map_mul,map_ofNat,h,zero_mul] at z
  calc g x=(n:S) := sub_eq_zero.mp z
       _=primeScalar h (n:ZMod 5) := (map_natCast _ _).symm
       _=primeScalar h (PadicInt.toZMod x) := by rw [show (n:ZMod 5)=_ by simp [n]]

/-- Once the two radical generators reduce to their scalar parts, the map
on the whole original forty-dimensional order factors through F₅. -/
theorem binary_scalar_image {S : Type*} [CommRing S] (a:ℤ_[5]) (g:BinaryRing a→+*S)
    (h : (5:S)=0) (hd : g (betaB a-constant a a)=0) (he : g (eta a)=0) :
    g=(primeScalar h).comp (residue a) := by
  have base (x:ℤ_[5]) : g (constant a x)=primeScalar h (PadicInt.toZMod x) :=
    padic_scalar_image (g.comp (constantHom a)) h x
  have hz := congrArg g (eta_square a)
  simp only [map_pow,map_sub,map_one,he,zero_pow (by decide : 2≠0)] at hz
  have hb : g (betaB a)=g (constant a a) := sub_eq_zero.mp (by simpa only [map_sub] using hd)
  apply binary_ext
  · intro x; simpa only [RingHom.comp_apply,residue_constant] using base x
  · simpa only [RingHom.comp_apply,residue_zeta,map_one] using sub_eq_zero.mp hz.symm
  · simpa only [RingHom.comp_apply,residue_beta] using hb.trans (base a)
  · simpa only [RingHom.comp_apply,residue_eta,map_zero] using he

#print axioms padic_scalar_image
#print axioms binary_scalar_image
end
end BealCM.FiveFibre.IntegralTower
