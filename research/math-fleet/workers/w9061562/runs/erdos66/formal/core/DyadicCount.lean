import Init

namespace Erdos66

/-- Number of active shifts among indices strictly below a finite horizon. -/
def activeShifts (first : Nat) (c : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => activeShifts first c n h +
      if first ≤ h ∧ c h ≤ n then 1 else 0

private theorem twoPowMono {i j : Nat} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i ≤ j
    · have hh := ih e
      rw [Nat.pow_succ]
      omega
    · have : i = j + 1 := by omega
      subst i
      exact Nat.le_refl _

/-- A single shift in each dyadic interval yields an exact ordered mixed count:
all previous indices are present, and only the current index can be undecided.
The candidate shifts need only satisfy the displayed band. -/
theorem dyadicActiveCount {first t n h : Nat} {c : Nat → Nat}
    (low : ∀ k, 2 ^ k ≤ c k) (high : ∀ k, c k < 2 ^ (k + 1))
    (nlo : 2 ^ t ≤ n) (nhi : n < 2 ^ (t + 1))
    (hf : first ≤ t) (ht : t < h) :
    activeShifts first c n h = t - first + if c t ≤ n then 1 else 0 := by
  have before : ∀ j, j ≤ t → activeShifts first c n j = j - first := by
    intro j
    induction j with
    | zero => simp [activeShifts]
    | succ j ih =>
      intro hj
      have hshift : c j ≤ n :=
        Nat.le_trans (Nat.le_of_lt (high j)) (Nat.le_trans (twoPowMono hj) nlo)
      rw [activeShifts, ih (by omega)]
      by_cases hstart : first ≤ j
      · rw [if_pos ⟨hstart, hshift⟩]
        omega
      · rw [if_neg (by intro he; exact hstart he.1)]
        omega
  have atNext : activeShifts first c n (t + 1) =
      t - first + if c t ≤ n then 1 else 0 := by
    rw [activeShifts, before t (Nat.le_refl t)]
    simp [hf]
  induction h with
  | zero => omega
  | succ j ih =>
    by_cases he : t < j
    · have hj := Nat.le_trans (twoPowMono (show t + 1 ≤ j by omega)) (low j)
      rw [activeShifts, if_neg (by intro hp; have := hp.2; omega), Nat.add_zero, ih he]
    · have : j = t := by omega
      subst j
      exact atNext

end Erdos66

#print axioms Erdos66.dyadicActiveCount
