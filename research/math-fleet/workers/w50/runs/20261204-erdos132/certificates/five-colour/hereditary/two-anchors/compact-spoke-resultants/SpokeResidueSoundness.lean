import SpokeResultantTransfer
import SpokeResidueCore

namespace Erdos132.SpokeResidueSoundness
open Polynomial Erdos132.IntegerPolynomialTape Erdos132.SpokeResidueCore
open scoped Polynomial

theorem cast_value (p u : ℕ) (r : Row) :
    ((modValue p u r : ℤ) : ZMod p)=val (u : ZMod p) r := by
  induction r with
  | nil => simp [modValue,val]
  | cons c r ih => simp [modValue,val,ih]

theorem flatten_eq (p u : ℕ) (t : Table) :
    val (X : (ZMod p)[X]) (flatten p u t)=polynomial (u : ZMod p) t := by
  induction t with
  | nil => simp [flatten,val,polynomial]
  | cons r t ih =>
    change ((modValue p u r : ℤ) : (ZMod p)[X])+X*val X (flatten p u t)=
      C (val (u : ZMod p) r)+X*polynomial (u : ZMod p) t
    rw [ih,←cast_value]
    simp

theorem zero_coefficients (p : ℕ) (r : Row) (h : zeroList p r=true) :
    val (X : (ZMod p)[X]) r=0 := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    have parts : c%(p:Int)=0 ∧ zeroList p r=true := by simpa [zeroList] using h
    have cz : (c : ZMod p)=0 := by
      have z:=congrArg (fun t:ℤ=>(t : ZMod p)) parts.1
      simpa using z
    have polyzero:=congrArg (C : ZMod p→(ZMod p)[X]) cz
    simpa [val,ih parts.2] using polyzero

theorem coefficient {R : Type*} [CommRing R] (u : R) (t : Table) (j : ℕ) :
    (polynomial u t).coeff j=val u (t[j]?.getD []) := by
  induction t generalizing j with
  | nil => simp [polynomial,val]
  | cons c t ih =>
    cases j with
    | zero => simp [polynomial]
    | succ j => simp [polynomial,ih]

theorem excludes {m p : ℕ} [Fact p.Prime] (hm : 0<m) {z : ℂ} (u : ℕ)
    (complexRoot : IsPrimitiveRoot z m) (finiteRoot : IsPrimitiveRoot (u : ZMod p) m)
    (f e : Table) (df : ℕ) (du : SmallDual) (accepted : tested p u f e df du=true)
    (w : ℂ) (first : IntegerPolynomialTape.eval z w f=0) (last : IntegerPolynomialTape.eval z w e=0) : False := by
  obtain ⟨fdeg,pos,lead,pair⟩ : f.length≤df+1 ∧ df≠0 ∧ modValue p u (f[df]?.getD [])%(p:Int)≠0 ∧
      zeroList p (add (add (mul du.left (flatten p u f)) (mul du.right (flatten p u e))) [-1])=true := by
    simpa [tested] using accepted
  have head : (polynomial (u : ZMod p) f).coeff df≠0 := by
    intro h
    rw [coefficient,←cast_value] at h
    exact lead (Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
  have id:=zero_coefficients _ _ pair
  simp only [val_add,val_mul,flatten_eq,val,Int.cast_neg,Int.cast_one,mul_zero,add_zero] at id
  have cp : IsCoprime (polynomial (u : ZMod p) f) (polynomial (u : ZMod p) e) := by
    refine ⟨val (X : (ZMod p)[X]) du.left,val (X : (ZMod p)[X]) du.right,?_⟩
    linear_combination id
  exact SpokeResultantTransfer.coprime_excludes hm complexRoot finiteRoot f e df e.length
    fdeg (by omega) (Or.inl pos) head cp w first last

end Erdos132.SpokeResidueSoundness
#print axioms Erdos132.SpokeResidueSoundness.flatten_eq
#print axioms Erdos132.SpokeResidueSoundness.excludes
