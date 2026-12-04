import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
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

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

end MathFleet.W23.A401119
