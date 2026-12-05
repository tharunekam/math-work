prelude
import TernaryCover

namespace A154258.PeriodBound

/-- Removing the terminal binary pair leaves exactly the multiples of
3^k uncovered. The k other layers have two residues each. -/
theorem shell_union_exact (k n : Nat) :
    (∃ i < k, shell i n) ↔ ¬3^k ∣ n := by
  constructor
  · rintro ⟨i, hi, hs⟩ hd
    exact shell_tail_exclusive hi hs ((tail_iff _ _).mpr hd)
  · intro hd
    rcases ternary_cover k n with h | h
    · exact h
    · exact False.elim (hd ((tail_iff _ _).mp h))

/-- Each positive index strictly below 3^k is covered by these k pairs. -/
theorem shells_cover_initial_gap {k n : Nat} (hn : 0 < n) (hlt : n < 3^k) :
    ∃ i < k, shell i n := by
  apply (shell_union_exact k n).mpr
  intro hd
  exact Nat.not_le_of_gt hlt (Nat.le_of_dvd hn hd)

/-- The consecutive run beginning at one stops at the next index. -/
theorem shells_miss_endpoint (k : Nat) : ¬ ∃ i < k, shell i (3^k) := by
  rw [shell_union_exact]
  exact fun h => h (Nat.dvd_refl _)

#print axioms shell_union_exact
#print axioms shells_cover_initial_gap
#print axioms shells_miss_endpoint

end A154258.PeriodBound
