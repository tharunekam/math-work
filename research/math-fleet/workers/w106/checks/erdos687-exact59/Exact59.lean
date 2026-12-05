import Finite59
import Witness59

namespace Fleet687.Exact59

theorem isCoveredByResidues_iff_length_le_117 (h : ℕ) :
    Green46.IsCoveredByResidues 59 h ↔ h ≤ 117 := by
  constructor
  · rintro ⟨a, cover⟩
    apply (cover_iff_length_le_117 h).mp
    refine ⟨a, fun m lo hi => ?_⟩
    obtain ⟨p, small, prime, hit⟩ := cover m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
    exact ⟨p, small, (primeByDivisors_iff_natPrime p).mpr prime, hit⟩
  · intro bound
    obtain ⟨a, cover⟩ := cover_117
    refine ⟨a, fun m hm => cover m ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨lo, Nat.le_trans hi bound⟩

theorem no_cover_118 : ¬ Green46.IsCoveredByResidues 59 118 := by
  rw [isCoveredByResidues_iff_length_le_117]
  decide

/-- The covering value for all seventeen primes through 59. -/
theorem Y_fifty_nine : Erdos687.Y 59 = 117 := by
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨cover_117, fun y hy =>
    (isCoveredByResidues_iff_length_le_117 y).mp hy⟩

end Fleet687.Exact59

#print axioms Fleet687.Exact59.isCoveredByResidues_iff_length_le_117
#print axioms Fleet687.Exact59.no_cover_118
#print axioms Fleet687.Exact59.Y_fifty_nine
