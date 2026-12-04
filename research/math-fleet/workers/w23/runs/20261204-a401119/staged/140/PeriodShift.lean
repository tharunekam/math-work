import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PeriodPolynomial
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem second_power_poly_cubic {K:Type*} [Field K] [CharP K 2] (h:K) (a b:ℕ) :
    let p:=h^(2^a)
    let q:=h^(2^b)
    secondPowerPoly h (1+2^a+2^b)=
      C (p+q)*X+C (h+q)*X^(2^a)+C (h+p)*X^(2^b)+C (h+p+q+h*p+h*q+p*q) := by
  have ex (t:K) : (X+C t)^(1+2^a+2^b) =
      (X+C t)*(X^(2^a)+C (t^(2^a)))*(X^(2^b)+C (t^(2^b))) := by
    simp only [pow_add,pow_one,add_pow_char_pow,map_pow]
  dsimp only
  simpa only [secondPowerPoly,taylor_X_pow,ex,one_pow,add_pow_char_pow,map_add,map_mul,map_one,
    pow_add,pow_one] using cubic_polarization_ring (X:K[X]) (X^(2^a)) (X^(2^b))
      (C h) (C (h^(2^a))) (C (h^(2^b)))

theorem cubic_power_period_rigid {K:Type*} [Field K] [CharP K 2] {h:K} {a b:ℕ}
    (ha:0< a) (hab:a< b) (hz:secondPowerPoly h (1+2^a+2^b)=0) : h=0 ∨ h=1 := by
  let p:=h^(2^a)
  let q:=h^(2^b)
  have ha1 : 1<2^a:=Nat.one_lt_two_pow ha.ne'
  have hab1 : 2^a<2^b:=Nat.pow_lt_pow_right (by decide) hab
  rw [second_power_poly_cubic] at hz
  change C (p+q)*X+C (h+q)*X^(2^a)+C (h+p)*X^(2^b)+C (h+p+q+h*p+h*q+p*q)=0 at hz
  have eqA:=congrArg (fun P:K[X]=>P.coeff (2^a)) hz
  have eqB:=congrArg (fun P:K[X]=>P.coeff (2^b)) hz
  have eq0:=congrArg (fun P:K[X]=>P.coeff 0) hz
  have hp:h=p:=CharTwo.add_eq_zero.mp (by
    simpa [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ha1.ne,ha1.ne',hab1.ne,hab1.ne',
      (lt_trans ha1 hab1).ne,(lt_trans ha1 hab1).ne'] using eqB)
  have hq:h=q:=CharTwo.add_eq_zero.mp (by
    simpa [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,ha1.ne,ha1.ne',hab1.ne,hab1.ne',
      (lt_trans ha1 hab1).ne,(lt_trans ha1 hab1).ne'] using eqA)
  have h0 : h+h+h+h*h+h*h+h*h=0:=by
    simpa [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,←hp,←hq,Nat.two_pow_pos] using eq0
  have hs:h*(h+1)=0:=by
    have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
    linear_combination h0-(h+h*h)*hc
  rcases mul_eq_zero.mp hs with h|h
  · exact Or.inl h
  · exact Or.inr (CharTwo.add_eq_zero.mp h)

theorem second_power_period_polynomial {K:Type*} [Field K] [Fintype K] {h:K} {d:ℕ}
    (hd:d< Fintype.card K) (hh:∀ x:K,(x+(1+h))^d+(x+h)^d+(x+1)^d+x^d=0) :
    secondPowerPoly h d=0 := by
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
  · intro x
    simpa only [secondPowerPoly,eval_add,taylor_eval,eval_pow,eval_X,id_eq] using hh x
  · refine lt_of_le_of_lt ?_ hd
    dsimp only [secondPowerPoly]
    apply (natDegree_add_le _ _).trans
    refine max_le ?_ (le_of_eq natDegree_X_pow)
    apply (natDegree_add_le _ _).trans
    refine max_le ?_ (by rw [natDegree_taylor,natDegree_X_pow])
    apply (natDegree_add_le _ _).trans
    rw [natDegree_taylor,natDegree_taylor,natDegree_X_pow,max_self]

end

end MathFleet.W23.A401119
