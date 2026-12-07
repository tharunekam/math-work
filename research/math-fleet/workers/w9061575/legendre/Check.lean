import Wheel

namespace A257926Finite.Legendre

/-- Test a consecutive block of a Boolean certificate without allocating a finite set. -/
def allOK (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, k => f k && allOK f n (k+1)

theorem getOK {f : ℕ → Bool} (n k i : ℕ) (hl : k ≤ i) (hr : i < k+n)
    (h : allOK f n k = true) : f i = true := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    change (f k && allOK f n (k+1)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases eq : i = k
    · simpa [eq] using h.1
    · exact ih (k+1) (by omega) (by omega) h.2

theorem joinOK {f : ℕ → Bool} (m n k : ℕ) (hm : allOK f m k = true)
    (hn : allOK f n (k+m) = true) : allOK f (m+n) k = true := by
  induction m generalizing k with
  | zero => simpa using hn
  | succ m ih =>
    change (f k && allOK f m (k+1)) = true at hm
    rw [Bool.and_eq_true] at hm
    rw [Nat.succ_add]
    change (f k && allOK f (m+n) (k+1)) = true
    rw [Bool.and_eq_true]
    refine ⟨hm.1, ih (k+1) hm.2 ?_⟩
    have he : k + 1 + m = k + (m + 1) := by omega
    rw [he]
    exact hn

abbrev Gap (d p : ℕ) := d < p ∧ p.Prime ∧
  ∀ i : Fin (p - (d+1)), ¬(d+1+i.val).Prime

theorem next_of_gap {d p : ℕ} (h : Gap d p) : Next d p := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro q hq hdq
  by_contra! hqp
  let i : Fin (p-(d+1)) := ⟨q-(d+1), by omega⟩
  have he : d + 1 + i.val = q := by dsimp [i]; omega
  exact h.2.2 i (he.symm ▸ hq)

end A257926Finite.Legendre
