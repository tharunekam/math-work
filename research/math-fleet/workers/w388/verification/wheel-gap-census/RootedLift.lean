prelude
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Nat.Sum

namespace WheelRootedLift

/-- The old gap at a surviving left endpoint and the total extra width in
    its unique possibly expanded lift. -/
structure Row where
  gap : Nat
  extra : Nat

/-- For q≥2 there are n+1=q−1 surviving copies. At most one can lose its
    old right endpoint, so n=q−2 copies retain the original width. -/
def lift (n : Nat) (r : Row) : List Nat :=
  (r.gap + r.extra) :: List.replicate n r.gap

def oldGaps (rs : List Row) : List Nat := rs.map Row.gap

def newGaps (n : Nat) : List Row → List Nat
  | [] => []
  | r :: rs => lift n r ++ newGaps n rs

def exceeds (threshold : Nat) (gaps : List Nat) : Nat :=
  gaps.countP fun g => decide (threshold < g)

def crossings (threshold : Nat) (rs : List Row) : Nat :=
  rs.countP fun r => decide (r.gap ≤ threshold ∧ threshold < r.gap + r.extra)

private theorem tail_row (n threshold : Nat) (r : Row) :
    exceeds threshold (lift n r) =
      (n+1) * (if threshold < r.gap then 1 else 0) +
      (if r.gap ≤ threshold ∧ threshold < r.gap + r.extra then 1 else 0) := by
  by_cases past : threshold < r.gap
  · have further : threshold < r.gap + r.extra := by omega
    have excluded : ¬r.gap ≤ threshold := by omega
    simp [exceeds, lift, List.countP_replicate, past, further, excluded, Nat.add_comm]
  · have before : r.gap ≤ threshold := by omega
    by_cases enters : threshold < r.gap + r.extra <;>
      simp [exceeds, lift, List.countP_replicate, past, before, enters]

/-- The increase at a fixed physical threshold is exactly the number of
    distinguished surviving copies whose extended gap crosses the threshold. -/
theorem tail_gain (n threshold : Nat) (rs : List Row) :
    exceeds threshold (newGaps n rs) =
    (n+1) * exceeds threshold (oldGaps rs) + crossings threshold rs := by
  induction rs with
  | nil => simp [exceeds, newGaps, oldGaps, crossings]
  | cons r rs ih =>
    have append (a b : List Nat) : exceeds threshold (a++b) =
        exceeds threshold a + exceeds threshold b := List.countP_append
    have edge := tail_row n threshold r
    unfold newGaps
    rw [append, edge, ih]
    by_cases past : threshold < r.gap <;>
      by_cases enters : r.gap ≤ threshold ∧ threshold < r.gap + r.extra <;>
        simp [oldGaps, crossings, exceeds, past, enters, Nat.mul_add] <;> omega

theorem stochastic_dominance (n threshold : Nat) (rs : List Row) :
    (n+1) * exceeds threshold (oldGaps rs) ≤ exceeds threshold (newGaps n rs) :=
  (tail_gain n threshold rs) ▸ (Nat.le_add_right _ _)

theorem unnormalized_gain_le (n threshold : Nat) (rs : List Row) :
    exceeds threshold (newGaps n rs) ≤
      (n+1) * exceeds threshold (oldGaps rs) + rs.length := by
  rw [tail_gain]
  have h : crossings threshold rs ≤ rs.length := List.countP_le_length
  omega

#print axioms tail_gain
#print axioms stochastic_dominance
#print axioms unnormalized_gain_le

end WheelRootedLift
