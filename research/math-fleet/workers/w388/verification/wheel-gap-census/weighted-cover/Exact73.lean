import Canonical73
import WeightAll
import WeightParity

/-!
# The finite covering value at 73

The original residue-covering predicate and the weighted capacity certificate determine
the exact cutoff between covers of length 189 and 190.
-/

namespace Wheel73Cover

/-- The extremal lower covering together with the integer capacity certificate
    determines the finite value of the project's original Y exactly. -/
theorem canonical_exact_value : Erdos687.Y 73 = 189 := by
  refine Nat.le_antisymm ?_ canonical_lower_bound
  have no190 : ¬Green46.IsCoveredByResidues 73 190 := by
    rintro ⟨a, ha⟩
    apply WheelWeighted73.no_190_from_odd WheelWeighted73.no_odd_cover
    refine ⟨a, ?_⟩
    intro m lo hi
    obtain ⟨p, bound, prime, congruent⟩ := ha m (Finset.mem_Icc.mpr ⟨lo, hi⟩)
    exact ⟨p, bound, Nat.prime_def_lt'.mp prime, congruent⟩
  change sSup {n : ℕ | Green46.IsCoveredByResidues 73 n} ≤ 189
  apply csSup_le
  · refine ⟨0, fun _ => 0, ?_⟩
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    omega
  · intro k covered
    by_contra h
    have lower : 190 ≤ k := by omega
    apply no190
    obtain ⟨a, ha⟩ := covered
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    exact ha m (Finset.mem_Icc.mpr ⟨lo,hi.trans lower⟩)

end Wheel73Cover

#print axioms Wheel73Cover.canonical_exact_value
