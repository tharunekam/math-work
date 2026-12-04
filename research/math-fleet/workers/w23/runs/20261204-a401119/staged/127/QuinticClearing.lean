import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticScaling
import FleetResearch.W23.A401119.QuinticField
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem as_square_add (a b : K) : (a+b)^2=a^2+b^2 := by
  change (a+b)^(2^1)=a^(2^1)+b^(2^1)
  rw [add_pow_char_pow]

end

section

open OMA.S_oeis_a401119

theorem negative_gold_evaluation {n d k : ℕ} (hn : n≠0) (hM : 2^n-1∣d+(2^k+1))
    (x : GaloisField 2 n) (hx : x≠0) : x^d=(x*x^(2^k))⁻¹ := by
  let _ : Fintype (GaloisField 2 n):=Fintype.ofFinite _
  have hp : x^(2^n-1)=1 := by
    simpa only [←Nat.card_eq_fintype_card,GaloisField.card 2 n hn] using
      FiniteField.pow_card_sub_one_eq_one x hx
  obtain ⟨r,hr⟩:=hM
  apply mul_right_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx))
  rw [inv_mul_cancel₀ (mul_ne_zero hx (pow_ne_zero _ hx)),
    show x*x^(2^k)=x^(2^k+1) by rw [pow_succ,mul_comm],←pow_add,hr,pow_mul,hp,one_pow]

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem negative_quintic_clear {n d : ℕ} (hn : n≠0) (hM : 2^n-1∣d+5)
    (x : GaloisField 2 n) (hx : x≠0) (hx1 : x+1≠0) :
    ((x+1)^d+x^d)*(x^2+x)^5=(x^2+x)^2+(x^2+x)+1 := by
  let K:=GaloisField 2 n
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  have hneg (z:K) (hz:z≠0) : z^d=(z^5)⁻¹ := by
    rw [negative_gold_evaluation (k:=2) hn hM z hz,show z*z^(2^2)=z^5 by ring]
  have hf : (x+1)^4=x^4+1 := by
    change (x+1)^(2^2)=x^(2^2)+1
    rw [add_pow_char_pow,one_pow]
  have hden : (x^2+x)^5=x^5*(x+1)^5 := by rw [←mul_pow];ring
  rw [hneg (x+1) hx1,hneg x hx,hden,add_mul,
    show ((x+1)^5)⁻¹*(x^5*(x+1)^5)=x^5*(((x+1)^5)⁻¹*(x+1)^5) by ring,
    show (x^5)⁻¹*(x^5*(x+1)^5)=((x^5)⁻¹*x^5)*(x+1)^5 by ring,
    inv_mul_cancel₀ (pow_ne_zero _ hx1),inv_mul_cancel₀ (pow_ne_zero _ hx),
    mul_one,one_mul,as_square_add,show (x+1)^5=(x+1)^4*(x+1) by ring,hf]
  linear_combination (x^5-x^2)*hc

end

end MathFleet.W23.A401119
