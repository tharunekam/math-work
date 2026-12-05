prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811HeadCertificate

def digitProduct : Nat → Nat → Nat
  | 0, _ => 1
  | places+1, n => if n=0 then 1 else n%10 * digitProduct places (n/10)

def maxHead : Nat → Nat
  | 0 => 0
  | n+1 => max (digitProduct 2 n) (maxHead n)

theorem le_maxHead {a n : Nat} (h : a < n) : digitProduct 2 a ≤ maxHead n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxHead]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with earlier | rfl
    · exact Nat.le_trans (ih earlier) (Nat.le_max_right _ _)
    · exact Nat.le_max_left _ _

def totalCap : Nat → Nat
  | 0 => 0
  | q+1 => totalCap q + maxHead (99/(q+1)+1)

set_option maxRecDepth 65536 in
theorem value : totalCap 99 = 385 := by decide +kernel

end OMA.A093811HeadCertificate
