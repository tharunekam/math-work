import FleetHelpers.CycleLemma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The unit-sum cycle lemma applied to occupancy counts in a cyclic list of colour classes. -/

namespace FleetHelpers.CyclicOccupancy

open Finset FleetHelpers.CycleLemma

def window (n : ℕ) (a : ℕ → ℕ) (j s : ℕ) : ℕ :=
  ∑ t ∈ range s, a ((j+t)%n)

def Admissible (n : ℕ) (a : ℕ → ℕ) (j : ℕ) : Prop :=
  j < n ∧ ∀ s : ℕ, 0 < s → s ≤ n → s < window n a j s

theorem shift_sum (n : ℕ) (a : ℕ → ℕ) (j s : ℕ) :
    window n a 0 (j+s) = window n a 0 j + window n a j s := by
  simp only [window, zero_add, sum_range_add]

theorem full_sum {n : ℕ} (a : ℕ → ℕ) : window n a 0 n = ∑ t ∈ range n, a t := by
  unfold window
  exact sum_congr rfl fun t ht => by rw [zero_add, Nat.mod_eq_of_lt (mem_range.mp ht)]

theorem exists_unique_admissible {n : ℕ} (hn : 0 < n) (a : ℕ → ℕ)
    (total : ∑ t ∈ range n, a t = n+1) : ∃! j, Admissible n a j := by
  let height := fun j : ℕ => (window n a 0 j : ℤ) - (j : ℤ)
  have periodic (i : ℕ) : window n a n i = window n a 0 i := by
    simp [window, Nat.add_mod]
  have drift (i : ℕ) (_ : i < n) : height (n+i) = height i + 1 := by
    have split := shift_sum n a n i
    rw [full_sum, total, periodic] at split
    dsimp [height]
    omega
  have convert (j : ℕ) : Good n height j ↔ Admissible n a j := by
    apply and_congr_right
    intro _
    constructor <;> intro h s hs sn
    · have hlt := h s hs sn
      have split := shift_sum n a j s
      dsimp [height] at hlt
      omega
    · have hlt := h s hs sn
      have split := shift_sum n a j s
      dsimp [height]
      omega
  obtain ⟨j,good,unique⟩ := exists_unique_good hn height drift
  exact ⟨j,(convert j).mp good,fun b h => unique b ((convert b).mpr h)⟩

end FleetHelpers.CyclicOccupancy
