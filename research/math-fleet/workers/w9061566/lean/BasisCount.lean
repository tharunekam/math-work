import FiniteCount

namespace Erdos28.Basis

/-- Removing one occurrence of the greatest covered integer preserves every
smaller integer in the covered interval. The list may contain repetitions. -/
theorem interval_length (lo n : Nat) (l : List Nat)
    (covers : ∀ t, lo ≤ t → t < lo + n → t ∈ l) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have last := covers (lo+n) (by omega) (by omega)
    have small := ih (l.erase (lo+n)) (fun t ht hu =>
      (List.mem_erase_of_ne (by omega : t ≠ lo+n)).2 (covers t ht (by omega)))
    rw [List.length_erase_of_mem last] at small
    have := List.length_pos_of_mem last
    omega

private theorem lengths (l r : List Nat) :
    (FiniteCount.sums l r).length = l.length * r.length := by
  induction l with
  | nil => simp [FiniteCount.sums]
  | cons a l ih => simpa [FiniteCount.sums, Nat.succ_mul, Nat.add_comm] using congrArg (r.length + ·) ih

/-- Each target below N is represented using two operands below N. The
accepted list only has to contain the elements of A up to this bound. -/
theorem square_lower (A : Nat → Prop) (lo N : Nat) (D : List Nat)
    (accepted : ∀ x, x < N → A x → x ∈ D)
    (basis : ∀ t, lo ≤ t → ∃ x y, A x ∧ A y ∧ x+y=t) :
    N - lo ≤ D.length ^ 2 := by
  by_cases enough : lo ≤ N
  · rw [Nat.pow_two, ← lengths]
    apply interval_length lo
    intro t hlo ht
    obtain ⟨x, y, hx, hy, e⟩ := basis t hlo
    apply List.mem_flatMap.mpr
    refine ⟨x, accepted x (by omega) hx, ?_⟩
    exact List.mem_map.mpr ⟨y, accepted y (by omega) hy, e⟩
  · have : N-lo=0 := by omega
    rw [this]
    exact Nat.zero_le _

/-- Standard cardinality estimate for an actual finite prefix of a cofinite
two-term basis, without a decidability assumption on the infinite set. -/
theorem prefix_lower (A : Nat → Prop) (lo N : Nat)
    (basis : ∀ t, lo ≤ t → ∃ x y, A x ∧ A y ∧ x+y=t) :
    ∃ D : List Nat, D.Nodup ∧ (∀ x, x ∈ D ↔ x < N ∧ A x) ∧
      N - lo ≤ D.length ^ 2 ∧ (2*lo ≤ N → N ≤ 2*D.length^2) := by
  classical
  let D := (List.range N).filter (fun x => decide (A x))
  have mem (x : Nat) : x ∈ D ↔ x < N ∧ A x := by simp [D, List.mem_range]
  have size := square_lower A lo N D (fun x hx ha => (mem x).2 ⟨hx,ha⟩) basis
  exact ⟨D, (List.nodup_range (n := N)).filter _, mem, size, by omega⟩

#print axioms square_lower
#print axioms prefix_lower
end Erdos28.Basis
