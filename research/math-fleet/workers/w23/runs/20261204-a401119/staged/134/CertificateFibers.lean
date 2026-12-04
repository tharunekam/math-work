import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.CertificateField
import FleetResearch.W23.A401119.CertificateTrace
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_weight_step {W B T b X : K} (ih : W^2+W=B*X+b*T^2) :
    (W+B*X)^2+(W+B*X)=(B^2+b)*X^2+b*(T+X)^2 := by
  have hcancel (u v : K) : (u+v)+u=v := by
    rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  calc
    (W+B*X)^2+(W+B*X)=((W^2+W)+B*X)+(B*X)^2 := by rw [as_square_add]; ring
    _ = b*T^2+B^2*X^2 := by rw [ih,hcancel,mul_pow]
    _ = (B^2*X^2+b*T^2)+(b*X^2+b*X^2) := by
      rw [CharTwo.add_self_eq_zero,add_zero,add_comm]
    _ = (B^2+b)*X^2+b*(T+X)^2 := by rw [as_square_add]; ring

theorem asWeighted_artinSchreier (a β : K) (n : ℕ) :
    (asWeighted a β n)^2+asWeighted a β n=
      asTraceSum n β*a^(2^n)+β*(asTraceSum n a)^2 := by
  induction n with
  | zero => simp [asWeighted,asTraceSum]
  | succ n ih =>
    have hs:=as_weight_step ih
    rw [asTraceSum_shift,as_frob_succ,←asTraceSum_succ] at hs
    exact hs

theorem exists_artinSchreier_iff_trace_zero {n : ℕ} {β : K}
    (hfix : ∀ x : K, x^(2^n)=x) (hβ : asTraceSum n β=1) (a : K) :
    (∃ y : K, y^2+y=a) ↔ asTraceSum n a=0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [asTraceSum_artinSchreier,hfix,CharTwo.add_self_eq_zero]
  · intro ha
    refine ⟨asWeighted a β n,?_⟩
    rw [asWeighted_artinSchreier,hβ,hfix,ha]
    simp

theorem galoisField_artinSchreier_iff {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ asTraceSum n a=0 := by
  obtain ⟨β,hβ⟩ := Algebra.trace_surjective (ZMod 2) (GaloisField 2 n) 1
  have hβ' : asTraceSum n β=1 := by rw [←algebraMap_trace_eq_asTraceSum hn,hβ,map_one]
  apply exists_artinSchreier_iff_trace_zero (β:=β) _ hβ'
  intro x
  let _ : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  rw [←GaloisField.card 2 n hn,Nat.card_eq_fintype_card,FiniteField.pow_card]

theorem galoisField_artinSchreier_iff_algebraTrace {n : ℕ} (hn : n≠0) (a : GaloisField 2 n) :
    (∃ y : GaloisField 2 n, y^2+y=a) ↔ Algebra.trace (ZMod 2) (GaloisField 2 n) a=0 := by
  rw [galoisField_artinSchreier_iff hn,←algebraMap_trace_eq_asTraceSum hn]
  constructor
  · intro h
    apply (algebraMap (ZMod 2) (GaloisField 2 n)).injective
    simpa only [map_zero] using h
  · intro h
    rw [h,map_zero]

def pairCenter (x : K) : K := x^2+x

theorem pair_center_translate (x : K) : pairCenter (x+1)=pairCenter x := by
  have hs : (x+1)^2=x^2+1 := by
    change (x+1)^(2^1)=x^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  unfold pairCenter
  rw [hs,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem dickson_pair_eval (x : K) (d : ℕ) :
    dicksonPairValue (pairCenter x) d = (x+1)^d+x^d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [dicksonPairValue,CharTwo.add_self_eq_zero]
  | one => simp [dicksonPairValue,add_right_comm,CharTwo.add_self_eq_zero]
  | more d h0 h1 =>
    have H (a : K) : a + pairCenter a = a^2 := by
      unfold pairCenter
      rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
    have hs (a : K) : a^(d+1)+pairCenter a*a^d=a^(d+2) := by
      calc
        a^(d+1)+pairCenter a*a^d = a^d*(a+pairCenter a) := by rw [pow_succ a d]; ring
        _ = a^(d+2) := by rw [H,pow_add]
    rw [dicksonPairValue,h1,h0]
    calc
      (x+1)^(d+1)+x^(d+1)+pairCenter x*((x+1)^d+x^d) =
          ((x+1)^(d+1)+pairCenter (x+1)*(x+1)^d)+(x^(d+1)+pairCenter x*x^d) := by
            rw [pair_center_translate]; ring
      _ = _ := by rw [hs,hs]

end

end MathFleet.W23.A401119
