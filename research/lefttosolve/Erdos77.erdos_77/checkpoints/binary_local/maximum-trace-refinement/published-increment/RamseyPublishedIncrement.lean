import Support
import RamseyIncrement.MainTheorem

namespace Erdos77Increment

open SimpleGraph

/-- The donor's Nat.find on finite avoiding colourings agrees with the
canonical Formal Conjectures Ramsey number on the same toolchain. -/
theorem donor_eq_classical (k l : ℕ) :
    RamseyIncrement.ramseyNumber k l=classicalRamsey k l := by
  apply Nat.le_antisymm
  · by_contra! below
    obtain ⟨G,red,blue⟩ := RamseyIncrement.hasRamseyColoring_of_lt_ramseyNumber below
    have card : classicalRamsey k l≤Fintype.card (Fin (classicalRamsey k l)) := by simp
    rcases Erdos77Bounds.classicalRamsey_property_of_card k l card G with h|h
    · exact h.not_cliqueFree red
    · exact h.not_cliqueFree blue
  · by_contra! below
    obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt below
    exact RamseyIncrement.ramseyNumber_forces k l G ⟨red,blue⟩

/-- Tatarević's two-parameter increment, with the canonical Ramsey number. -/
theorem published_increment (k l : ℕ) (hk : 5≤k) (hl : 5≤l) :
    classicalRamsey k l + 2*k + 2*l≤classicalRamsey (k+1) (l+1) := by
  simpa only [donor_eq_classical] using RamseyIncrement.ramsey_increment_plus_symmetric hk hl

theorem published_diagonal_increment (k : ℕ) (hk : 5≤k) :
    diagonalRamsey k+4*k≤diagonalRamsey (k+1) := by
  have inc := published_increment k k hk hk
  change classicalRamsey k k+4*k≤classicalRamsey (k+1) (k+1)
  omega

end Erdos77Increment

#print axioms Erdos77Increment.donor_eq_classical
#print axioms Erdos77Increment.published_increment
#print axioms Erdos77Increment.published_diagonal_increment
