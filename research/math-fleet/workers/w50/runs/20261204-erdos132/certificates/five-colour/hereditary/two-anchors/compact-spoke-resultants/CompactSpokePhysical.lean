import CompactSpokeCore
import SpokeResidueSoundness
import FourSpokeTapeChart

namespace Erdos132.CompactSpokeChart
open Polynomial Erdos132.IntegerPolynomialTape Erdos132.SpokeResidueCore
open Erdos132.FourSpokeTapeChart
open scoped Polynomial

def required (m : ℕ) (z w x : ℂ) : CompactSpokeChart.Evidence→Prop
  | .fourth _ _ t => ∃h<m+m/2,dist x (z^t)=FourSpokeChart.old m z w h
  | _=>True

private theorem constant_ne {m p : ℕ} [Fact p.Prime] (hm : 0<m) {z : ℂ} (u : ℕ)
    (cz : IsPrimitiveRoot z m) (gu : IsPrimitiveRoot (u : ZMod p) m)
    (c : Row) (nonzero : modValue p u c%(p:Int)≠0) : val z c≠0 := by
  let P:=val (X : ℤ[X]) c
  have transfer {R : Type*} [CommRing R] (v : R) : aeval v P=val v c := by
    let f:ℤ[X]→+*R:=(aeval v).toRingHom
    change f (val X c)=_
    rw [val_map]
    simp [f]
  intro zero
  have spec:=SpokeResultantTransfer.specializes hm cz gu P ((transfer z).trans zero)
  rw [transfer,←SpokeResidueSoundness.cast_value] at spec
  exact nonzero (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp spec))

theorem impossible {m p : ℕ} [Fact p.Prime] (hm : 3≤m) {z w x : ℂ} (prim : IsPrimitiveRoot z m)
    (u : ℕ) (gu : IsPrimitiveRoot (u:ZMod p) m) (wu : ‖w‖=1) (away : w^(2*m)≠1)
    (nc : x≠0) (oc : ‖x‖≠1) (modulus : Row) (vanish : val z modulus=0)
    (i j k : ℕ) (hi : i<m+m/2) (hj : j<m+m/2) (hk : k<m+m/2)
    (a : dist x 1=FourSpokeChart.old m z w i) (b : dist x z=FourSpokeChart.old m z w j)
    (c : dist x (z^2)=FourSpokeChart.old m z w k)
    (cert : CompactSpokeChart.Evidence) (passed : CompactSpokeChart.accepted m p u modulus i j k cert=true)
    (observed : required m z w x cert) : False := by
  have coords:=FourSpokeChart.coordinates hm prim wu i j k hi hj hk a b c
  have good:=FourSpokeChart.admissible hm prim wu away nc oc i j k coords
  have wn : w≠0 := by intro e;rw [e,norm_zero] at wu;norm_num at wu
  have first : IntegerPolynomialTape.eval z w (equation m i j k 0 i)=0 := by
    rw [eval_eq]
    apply FourSpokeChart.physical_equation hm prim wu i j k 0 i (by omega) hi coords
    simpa [FourSpokeChart.site,show 0<m by omega] using a
  have reduce (ls : List Cut) (g : Table)
      (check : identical modulus (equation m i j k 0 i) (times (cuts ls) g)=true) :
      IntegerPolynomialTape.eval z w g=0 := by
    have h:=eval_identical z w vanish check
    rw [first,eval_times] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (cuts_admissible prim.pow_eq_one wn away ls)
  cases cert with
  | center =>
    have h:=eval_identical z w vanish (a:=center m i j k) (b:=[]) passed
    have zero : (FourSpokeChart.center m z i j k).eval w=0 := by simpa [IntegerPolynomialTape.eval] using h
    exact good (by simp [FourSpokeChart.forbidden,zero])
  | unit =>
    have h:=eval_identical z w vanish (a:=outside m i j k) (b:=[]) passed
    have zero : (FourSpokeChart.outside m z i j k).eval w=0 := by simpa [IntegerPolynomialTape.eval] using h
    exact good (by simp [FourSpokeChart.forbidden,zero])
  | constant ls coeff =>
    obtain ⟨f,n⟩ : identical modulus (equation m i j k 0 i) (times (cuts ls) [coeff])=true ∧
        modValue p u coeff%(p:Int)≠0 := by simpa [CompactSpokeChart.accepted] using passed
    have zero:=reduce ls [coeff] f
    exact constant_ne (by omega) u prim gu coeff n (by simpa [IntegerPolynomialTape.eval] using zero)
  | fourth ls g t =>
    obtain ⟨f,ht,tests⟩ : identical modulus (equation m i j k 0 i) (times (cuts ls) g)=true ∧
        t<m ∧ (List.range (m+m/2)).all (fun h=>
          let E:=equation m i j k t h
          tested p u g E (g.length-1) (findDual p u g E))=true := by
      simpa [CompactSpokeChart.accepted] using passed
    obtain ⟨h,hh,distEq⟩:=observed
    have cell:=List.all_eq_true.mp tests h (List.mem_range.mpr hh)
    have second : IntegerPolynomialTape.eval z w (equation m i j k t h)=0 := by
      rw [eval_eq]
      exact FourSpokeChart.physical_equation hm prim wu i j k t h (by omega) hh coords
        (by simpa [FourSpokeChart.site,ht] using distEq)
    exact SpokeResidueSoundness.excludes (by omega) u prim gu _ _ _ _ cell w (reduce ls g f) second

end Erdos132.CompactSpokeChart
#print axioms Erdos132.CompactSpokeChart.impossible
