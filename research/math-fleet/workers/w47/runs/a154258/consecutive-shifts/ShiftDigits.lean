module
prelude
public import QuartetCore
public import Init.Data.List.Lemmas
@[expose] public section

namespace SunA154258.ConsecutiveShifts
open SunA154258.HardRectangle SunA154258.QuartetCore

/-- Binary Fibonacci digits, written with the highest column first and F_2 last. -/
def wordValue : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then fastFib (bs.length+2) else 0) + wordValue bs

def capacity : Nat → Nat
  | 0 => 0
  | k+1 => capacity k + fastFib (k+2)

theorem fib_positive (k : Nat) : 0 < fastFib (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < fastFib k + fastFib (k+1)
    omega

theorem capacity_formula (k : Nat) : capacity k + 2 = fastFib (k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change capacity k + fastFib (k+2) + 2 = fastFib (k+2) + fastFib (k+3)
    omega

theorem capacity_ge (k : Nat) : k ≤ capacity k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0 < fastFib (k+2) := fib_positive (k+1)
    change k+1 ≤ capacity k + fastFib (k+2)
    omega

theorem denomination (k : Nat) : fastFib (k+2) ≤ capacity k + 1 := by
  have h := capacity_formula k
  have hp := fib_positive k
  change capacity k + 2 = fastFib (k+1) + fastFib (k+2) at h
  omega

theorem represents_below_capacity (k n : Nat) (h : n ≤ capacity k) :
    ∃ ds : List Bool, ds.length = k ∧ wordValue ds = n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by change n ≤ 0 at h; omega
    exact ⟨[], rfl, hn.symm⟩
  | succ k ih =>
    cases Nat.lt_or_ge n (capacity k+1) with
    | inl h0 =>
      obtain ⟨ds,len,hs⟩ := ih n (by omega)
      exact ⟨false :: ds, by simp [len], by simp [wordValue,hs]⟩
    | inr h0 =>
      have den := denomination k
      change n ≤ capacity k + fastFib (k+2) at h
      obtain ⟨ds,len,hs⟩ := ih (n-fastFib (k+2)) (by omega)
      exact ⟨true :: ds, by simp [len], by simp [wordValue,len,hs]; omega⟩

theorem padded_input (n bound : Nat) :
    ∃ N : Nat, bound ≤ N ∧ N%12 = 0 ∧
      ∃ ds : List Bool, ds.length+1 = N ∧ wordValue ds = n := by
  let k := 12*(n+bound+1)-1
  have large : n ≤ k := by dsimp [k]; omega
  obtain ⟨ds,len,val⟩ := represents_below_capacity k n (Nat.le_trans large (capacity_ge k))
  refine ⟨k+1, ?_, ?_, ds, by omega, val⟩
  · dsimp [k]; omega
  · dsimp [k]; omega

theorem fib_period_three (n : Nat) : fastFib (n+3)%2 = fastFib n%2 := by
  change (fastFib (n+1)+(fastFib n+fastFib (n+1)))%2 = _
  omega

theorem even_fib_iff : (n : Nat) → (fastFib n%2 = 0 ↔ n%3 = 0)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k+3 => by rw [fib_period_three, even_fib_iff k]; omega

#print axioms padded_input
#print axioms even_fib_iff
end SunA154258.ConsecutiveShifts
