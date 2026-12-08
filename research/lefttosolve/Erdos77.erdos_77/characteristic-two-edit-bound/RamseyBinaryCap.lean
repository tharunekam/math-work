import Mathlib.Tactic

namespace Erdos77BinaryCap

/-- The parameter a denotes k−4. Separate the genuine small-spread conventions. -/
def oddCap (a : ℕ) : ℕ → ℕ
  | 0 => 2*a+5
  | m+1 => (2*a+5)*(2^(m+1)+1)

def evenCap (a : ℕ) : ℕ → ℕ
  | 0 => a+3
  | 1 => 3*(a+3)
  | m+2 => (3*a+7)*(2^(m+1)+1)

theorem even_to_odd (a m : ℕ) : evenCap a m+2 ≤ oddCap a m := by
  cases m with
  | zero => simp only [evenCap,oddCap]; omega
  | succ m =>
    cases m with
    | zero => simp only [evenCap,oddCap]; omega
    | succ m =>
      have ht : 2 ≤ 2^(m+1) := by
        have := Nat.pow_pos (by decide : 0 < 2) (n := m)
        rw [Nat.pow_succ]
        omega
      change (3*a+7)*(2^(m+1)+1)+2 ≤ (2*a+5)*(2^((m+1)+1)+1)
      rw [show 2^((m+1)+1)=2^(m+1)*2 by rw [Nat.pow_succ]]
      nlinarith [Nat.mul_le_mul_left a ht]

theorem odd_to_even (a m : ℕ) : oddCap a m+2 ≤ evenCap a (m+1) := by
  cases m with
  | zero => simp only [oddCap,evenCap]; omega
  | succ m =>
    change (2*a+5)*(2^(m+1)+1)+2 ≤ (3*a+7)*(2^(m+1)+1)
    let t : ℕ := 2^(m+1)+1
    change (2*a+5)*t+2 ≤ (3*a+7)*t
    have ht : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le _)
    nlinarith [Nat.zero_le (a*t)]

def bound (a r : ℕ) : ℕ :=
  if r%2=0 then evenCap a (r/2) else oddCap a (r/2)

theorem grows (a r : ℕ) : bound a r+2 ≤ bound a (r+1) := by
  by_cases h : r%2=0
  · have g : (r+1)%2≠0 := by omega
    have d : (r+1)/2=r/2 := by omega
    simp only [bound,if_pos h,if_neg g,d]
    exact even_to_odd a (r/2)
  · have g : (r+1)%2=0 := by omega
    have d : (r+1)/2=r/2+1 := by omega
    simp only [bound,if_neg h,if_pos g,d]
    exact odd_to_even a (r/2)

theorem absorbs_moved_diagonals (a s d : ℕ) :
    bound a s+2*d ≤ bound a (s+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have next := grows a (s+d)
    change _ ≤ bound a ((s+d)+1)
    omega

end Erdos77BinaryCap
#print axioms Erdos77BinaryCap.even_to_odd
#print axioms Erdos77BinaryCap.odd_to_even
#print axioms Erdos77BinaryCap.grows
#print axioms Erdos77BinaryCap.absorbs_moved_diagonals
