import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]

def differenceFiber (d : ℕ) (a b : K) : Set K :=
  {x : K | (x + a) ^ d + x ^ d = b}

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem galoisField_pow_mod (n d : ℕ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hr : d % (2 ^ n - 1) ≠ 0) (x : GaloisField 2 n) :
    x ^ d = x ^ (d % (2 ^ n - 1)) := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  by_cases hx : x = 0
  · simp [hx, hd, hr]
  have hp : x ^ (2 ^ n - 1) = 1 := by
    simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn] using
      (FiniteField.pow_card_sub_one_eq_one x hx)
  calc
    x ^ d = x ^ (d % (2 ^ n - 1) + (2 ^ n - 1) * (d / (2 ^ n - 1))) :=
      congrArg (fun e : ℕ => x ^ e) (Nat.mod_add_div d (2 ^ n - 1)).symm
    _ = x ^ (d % (2 ^ n - 1)) := by
      rw [pow_add, pow_mul, hp, one_pow, mul_one]

end

section

open OMA.S_oeis_a401119

theorem degree_two_fiber_one_full {d : ℕ} (hd : d≠0) (hr : d%3≠0) :
    differenceFiber d (1 : GaloisField 2 2) 1=Set.univ := by
  ext x
  simp only [Set.mem_univ,iff_true]
  change (x+1)^d+x^d=1
  have hrem (z : GaloisField 2 2) : z^d=z^(d%3) :=
    galoisField_pow_mod 2 d (by decide) hd hr z
  rw [hrem (x+1),hrem x]
  have ht := Nat.mod_lt d (by decide : 0<3)
  have ha : d%3=1 ∨ d%3=2 := by omega
  rcases ha with h | h
  · rw [h,pow_one,pow_one,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  · rw [h]
    have hc : (2 : GaloisField 2 2)=0 := CharP.cast_eq_zero _ 2
    linear_combination (x^2+x)*hc

end

end MathFleet.W23.A401119
