import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

def pairCenter (x : K) : K := x^2+x

def dicksonPairValue (t : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | d+2 => dicksonPairValue t (d+1)+t*dicksonPairValue t d

theorem pair_center_translate (x : K) : pairCenter (x+1)=pairCenter x := by
  have hs : (x+1)^2=x^2+1 := by
    change (x+1)^(2^1)=x^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  unfold pairCenter
  rw [hs,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

theorem pair_center_eq_iff {x y : K} : pairCenter x=pairCenter y ↔ x=y ∨ x=y+1 := by
  constructor
  · intro h
    have hh : pairCenter x+pairCenter y=0 := CharTwo.add_eq_zero.mpr h
    have hs : (x+y)^2=x^2+y^2 := by
      change (x+y)^(2^1)=x^(2^1)+y^(2^1)
      rw [add_pow_char_pow]
    have hprod : (x+y)*(x+y+1)=0 := by
      calc
        (x+y)*(x+y+1) = (x+y)^2+(x+y) := by ring
        _ = pairCenter x+pairCenter y := by rw [hs]; unfold pairCenter; ring
        _ = 0 := hh
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact Or.inl (CharTwo.add_eq_zero.mp h0)
    · rw [add_assoc] at h1
      exact Or.inr (CharTwo.add_eq_zero.mp h1)
  · intro h
    rcases h with h | h
    · rw [h]
    · rw [h,pair_center_translate]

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

theorem dickson_even_at_pair (x : K) (d : ℕ) :
    dicksonPairValue (pairCenter x) (2*d) = (dicksonPairValue (pairCenter x) d)^2 := by
  rw [dickson_pair_eval,dickson_pair_eval]
  have h (a b : K) : (a+b)^2 = a^2+b^2 := by
    change (a+b)^(2^1)=a^(2^1)+b^(2^1)
    rw [add_pow_char_pow]
  rw [h,←pow_mul,←pow_mul,Nat.mul_comm d 2]

theorem dickson_odd_at_pair (x : K) (d : ℕ) :
    dicksonPairValue (pairCenter x) (2*d+1) =
      dicksonPairValue (pairCenter x) (d+1)*dicksonPairValue (pairCenter x) d+(pairCenter x)^d := by
  rw [dickson_pair_eval,dickson_pair_eval,dickson_pair_eval]
  have ht : pairCenter x=(x+1)*x := by unfold pairCenter; ring
  have h1 (a : K) : a^(2*d+1)=(a^d)^2*a := by
    rw [pow_succ a (2*d),Nat.mul_comm 2 d,pow_mul]
  rw [ht,mul_pow,h1,h1,pow_succ (x+1) d,pow_succ x d]
  let A := (x+1)^d
  let B := x^d
  change A^2*(x+1)+B^2*x=(A*(x+1)+B*x)*(A+B)+A*B
  have hc : (x+x)=0 := CharTwo.add_self_eq_zero x
  have htwo : (1:K)+1=0 := CharTwo.add_self_eq_zero 1
  linear_combination -(A*B)*hc - (A*B)*htwo

end MathFleet.W23.A401119
