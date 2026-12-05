import FormalConjectures.ErdosProblems.«687»
import Finite73

/-!
# A residue cover of the first 189 positive integers

The explicit primorial gap yields a lower bound for the original covering function.
-/

namespace Wheel73Cover

/-- The 190-gap certificate gives a covering of the first 189 integers
    using the original covering predicate and the original Y definition. -/
theorem canonical_lower_bound : 189 ≤ Erdos687.Y 73 := by
  obtain ⟨c, hc, h⟩ := explicit_cover_189
  have cover : Green46.IsCoveredByResidues 73 189 := by
    refine ⟨fun _ => c, ?_⟩
    intro m member
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp member
    obtain ⟨p, hp, prime, dvd⟩ := h m lo hi
    exact ⟨p, hp, Nat.prime_def_lt'.mpr prime, (Nat.modEq_iff_dvd' (hi.trans hc)).mpr dvd⟩
  change 189 ≤ sSup {n : ℕ | Green46.IsCoveredByResidues 73 n}
  apply le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues 73 n})
  · exact ⟨primorial 73, fun _ hn => (Erdos687.lt_primorial_of_isCoveredByResidues hn).le⟩
  · exact cover

end Wheel73Cover

#print axioms Wheel73Cover.canonical_lower_bound
