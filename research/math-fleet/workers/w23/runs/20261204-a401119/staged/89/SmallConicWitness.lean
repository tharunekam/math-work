import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PackedPrimitive
import FleetResearch.W23.A401119.NormEightTrace
import Mathlib

/-! Two base fields for the norm-plus-eight conic. The coordinates (8,2)
and (78,18) are the recorded input preimages, not results of another search.
The four nonzero assertions are checked by multiplicative inverses, so no
primitivity hypothesis on the root of either binary modulus is required. -/

namespace MathFleet.W23.A401119

def packedConicWords (n red h k u v s iu iv iw isv : ℕ) : Prop :=
  (packedMul n red h h ^^^ h)=u ∧ (packedMul n red k k ^^^ k)=v ∧
  ((packedMul n red u u ^^^ packedMul n red u v) ^^^ packedMul n red v v)=1 ∧
  ((1 ^^^ u) ^^^ packedMul n red (packedMul n red u u) u)=s ∧
  packedMul n red u iu=1 ∧ packedMul n red v iv=1 ∧
  packedMul n red (u ^^^ v) iw=1 ∧ packedMul n red s isv=1

theorem packed_conic_base_witness {n red h k u v s iu iv iw isv : ℕ}
    (hn : 2≤n) (hf : packedPow n red 2 (n+1) (2^n)=2)
    (hc : packedConicWords n red h k u v s iu iv iw isv) :
    ∃ a b : GaloisField 2 n, Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 n) b=0 ∧ a≠0 ∧ b≠0 ∧ a≠b ∧
      a^2+a*b+b^2=1 ∧ 1+a+a^3≠0 := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob hn hf
  let V := packedValue z n
  have h2 := CharTwo.add_self_eq_zero (1 : GaloisField 2 n)
  have vmul (x y : ℕ) : V (packedMul n red x y)=V x*V y :=
    packed_mul_sound z h2 n red x y hz
  have vadd (x y : ℕ) : V (x ^^^ y)=V x+V y := packed_value_xor z h2 n x y
  have vone : V 1=1 := packed_value_one z (by omega)
  have nonzero (x y : ℕ) (ht : packedMul n red x y=1) : V x≠0 := by
    intro hx
    have he := vmul x y
    rw [ht,vone,hx,zero_mul] at he
    exact one_ne_zero he
  obtain ⟨hh,hk,hconic,hcubic,hu,hv,hd,hs⟩ := hc
  have aeq : (V h)^2+V h=V u := by
    simpa only [vadd,vmul,pow_two] using congrArg V hh
  have beq : (V k)^2+V k=V v := by
    simpa only [vadd,vmul,pow_two] using congrArg V hk
  have heq : (V u)^2+(V u)*(V v)+(V v)^2=1 := by
    simpa only [vadd,vmul,vone,pow_two] using congrArg V hconic
  have hse : 1+V u+(V u)^3=V s := by
    rw [show (V u)^3=((V u)*(V u))*(V u) by ring]
    simpa only [vadd,vmul,vone] using congrArg V hcubic
  refine ⟨V u,V v,(galoisField_artinSchreier_iff_algebraTrace (by omega) _).mp ⟨V h,aeq⟩,
    (galoisField_artinSchreier_iff_algebraTrace (by omega) _).mp ⟨V k,beq⟩,
    nonzero u iu hu,nonzero v iv hv,?_,heq,fun hzero => nonzero s isv hs (hse.symm.trans hzero)⟩
  intro hsame
  apply nonzero (u ^^^ v) iw hd
  rw [vadd,hsame,CharTwo.add_self_eq_zero]

theorem norm_eight_conic_base_seven :
    ∃ u v : GaloisField 2 7, Algebra.trace (ZMod 2) (GaloisField 2 7) u=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 7) v=0 ∧ u≠0 ∧ v≠0 ∧ u≠v ∧
      u^2+u*v+v^2=1 ∧ 1+u+u^3≠0 := by
  apply packed_conic_base_witness (red:=3) (h:=8) (k:=2) (u:=72) (v:=6)
    (s:=127) (iu:=99) (iv:=63) (iw:=95) (isv:=64)
  · decide
  · decide +kernel
  · unfold packedConicWords
    decide +kernel

theorem norm_eight_conic_base_eight :
    ∃ u v : GaloisField 2 8, Algebra.trace (ZMod 2) (GaloisField 2 8) u=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 8) v=0 ∧ u≠0 ∧ v≠0 ∧ u≠v ∧
      u^2+u*v+v^2=1 ∧ 1+u+u^3≠0 := by
  apply packed_conic_base_witness (red:=27) (h:=78) (k:=18) (u:=177) (v:=13)
    (s:=188) (iu:=224) (iv:=225) (iw:=189) (isv:=189)
  · decide
  · decide +kernel
  · unfold packedConicWords
    decide +kernel

end MathFleet.W23.A401119
