import Init

/-! Semantics of the interval prefix counters for the 204-cell combinatorial certificate. -/

namespace Green17Prefix204

def count (f : Nat → Bool) (s : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count f s n + (if f (s+n) then 1 else 0)

theorem count_join (f : Nat → Bool) (s m n : Nat) :
    count f s (m+n) = count f s m + count f (s+m) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    change count f s (m+n) + (if f (s+(m+n)) then 1 else 0) =
      count f s m + (count f (s+m) n + (if f ((s+m)+n) then 1 else 0))
    rw [ih,Nat.add_assoc s m n,Nat.add_assoc]

theorem length_bound (f : Nat → Bool) (s n : Nat) : count f s n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => cases h : f (s+n) <;> simp [count,h] <;> omega

def threshold (f : Nat → Bool) (i k : Nat) : Bool := decide (k ≤ count f 0 i)

theorem threshold_step (f : Nat → Bool) (i k : Nat) :
    threshold f (i+1) (k+1) = (threshold f i (k+1) || (f i && threshold f i k)) := by
  cases bit : f i <;> simp [threshold,count,bit,Nat.zero_add] <;> omega

theorem window_step (f : Nat → Bool) (s w k b : Nat)
    (bound : b ≤ count f s w) (before : threshold f s k = true) : threshold f (s+w) (k+b) = true := by
  simp only [threshold,decide_eq_true_eq] at before ⊢
  simpa only [count_join,Nat.zero_add] using Nat.add_le_add before bound

theorem parity_count (f : Nat → Bool) (n : Nat) :
    count f 0 (2*n) = count (fun j => f (2*j)) 0 n + count (fun j => f (2*j+1)) 0 n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [count,Nat.zero_add,ih]
    omega

theorem parity_cap (f : Nat → Bool) (total : count f 0 204 ≤ 16)
    (even : 8 ≤ count (fun j => f (2*j)) 0 102) (odd : 8 ≤ count (fun j => f (2*j+1)) 0 102) :
    count (fun j => f (2*j)) 0 102 = 8 ∧ count (fun j => f (2*j+1)) 0 102 = 8 := by
  have sum := parity_count f 102
  change count f 0 204 = _ at sum
  omega

#print axioms threshold_step
#print axioms window_step
#print axioms parity_cap
end Green17Prefix204
