prelude
import Init.Omega
import Init.Data.Nat.Lemmas

namespace PrimePeriodMatching

/-- Positions relative to the start of a block. The first hit uses the
one-based convention; later hits lie one row period apart. -/
def Hit (p r x : Nat) : Prop := ∃ k : Nat, x = r + p*k

theorem unique_hit_iff {p r H : Nat} (hp : 0 < p) :
    (∀ x, x ≤ H → Hit p r x → x = r) ↔ H < r+p := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro h'
    have hx : Hit p r (r+p) := ⟨1, by simp⟩
    have := h (r+p) (by omega) hx
    omega
  · rintro h x hx ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.mul_succ] at hx
      omega

/-- The two singleton intervals of nested row periods have this exact
intersection size; natural subtraction also handles the empty case. -/
theorem shared_singleton_count_formula {p q H : Nat} (hpq : p ≤ q) (hq : q ≤ H) :
    min p q - max (H-p) (H-q) = 2*p-H := by
  omega

/-- Two rows with the same first hit become simultaneously matchable at the
smaller period's second hit. This also covers widths below the first hit. -/
theorem equal_first_pair_threshold {p q r H : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    (∃ x y, x ≤ H ∧ y ≤ H ∧ Hit p r x ∧ Hit q r y ∧ x ≠ y) ↔ r+p ≤ H := by
  constructor
  · rintro ⟨x, y, hx, hy, hpx, hqy, hne⟩
    apply Nat.le_of_not_gt
    intro hlow
    have ex := (unique_hit_iff hp).2 (by omega) x hx hpx
    have ey := (unique_hit_iff (p := q) (by omega)).2 (by omega) y hy hqy
    exact hne (ex.trans ey.symm)
  · intro h
    exact ⟨r+p, r, h, by omega, ⟨1, by simp⟩, ⟨0, by simp⟩, by omega⟩

#print axioms unique_hit_iff
#print axioms shared_singleton_count_formula
#print axioms equal_first_pair_threshold
end PrimePeriodMatching
