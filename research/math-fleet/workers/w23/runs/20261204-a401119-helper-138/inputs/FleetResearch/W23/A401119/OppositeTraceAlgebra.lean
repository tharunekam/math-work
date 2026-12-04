import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeTraceMap (F : K →+* K) (T : K) : K := (T+1)*F T

end

section

variable {K : Type*} [Field K] [CharP K 2]

def oppositeDerivative (F Q : K →+* K) (x : K) : K :=
  (x+1)*F (x+1)*Q (x+1)+x*F x*Q x

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_actual_derivative (k m : ℕ) (x : K) :
    oppositeDerivative (iterateFrobenius K 2 k) (iterateFrobenius K 2 m) x=
      (x+1)^(2^m+2^k+1)+x^(2^m+2^k+1) := by
  simp only [oppositeDerivative,iterateFrobenius_def,pow_add,pow_one]
  ring

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_derivative_normal (F Q : K →+* K) (x : K) :
    oppositeDerivative F Q x=(x+Q x+1)*F x+x*Q x+(x+Q x+1) := by
  simp only [oppositeDerivative,map_add,map_one]
  linear_combination (x*F x*Q x)*CharTwo.add_self_eq_zero (1:K)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_derivative_trace (F Q : K →+* K) (x : K)
    (hq : Q (Q x)=x) (hc : Q (F x)=F (Q x)) :
    oppositeDerivative F Q x+Q (oppositeDerivative F Q x)=oppositeTraceMap F (x+Q x) := by
  rw [opposite_derivative_normal]
  simp only [map_add,map_mul,map_one,hq,hc,oppositeTraceMap]
  linear_combination CharTwo.add_self_eq_zero (x*Q x+x+Q x+1)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_pair_iff (F : K →+* K) (T d : K) :
    oppositeTraceMap F (T+d)=oppositeTraceMap F T ↔ d*F T=(T+d+1)*F d := by
  simp only [oppositeTraceMap,map_add]
  constructor <;> intro e
  · linear_combination e-CharTwo.add_self_eq_zero ((T+d+1)*F d)
  · linear_combination e+CharTwo.add_self_eq_zero ((T+d+1)*F d)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_coordinate_iff (F : K →+* K) (u d : K) (hd : d≠0) :
    oppositeTraceMap F (u*d+d)=oppositeTraceMap F (u*d) ↔ d*(F u+u+1)=1 := by
  rw [opposite_trace_pair_iff,map_mul]
  have hn : F d≠0 := (map_ne_zero F).mpr hd
  constructor
  · intro he
    have hh : (d*F u)*(F d)=(u*d+d+1)*F d := by simpa only [mul_assoc] using he
    have h := mul_right_cancel₀ hn hh
    linear_combination h+CharTwo.add_self_eq_zero (u*d+d)
  · intro he
    have h : d*F u=u*d+d+1 := by
      linear_combination he-CharTwo.add_self_eq_zero (u*d+d)
    rw [←mul_assoc,h]

end

end MathFleet.W23.A401119
