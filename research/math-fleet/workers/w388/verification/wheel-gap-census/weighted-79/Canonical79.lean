import FormalConjectures.ErdosProblems.«687»
import ExactCovered79

namespace Wheel79
/-- The Ziller–Morack lower witness and the integer-weight impossibility certificate
    determine the original residue-covering supremum at the twenty-second prime. -/
theorem canonical_exact_value : Erdos687.Y 79 = 199 := by
  obtain ⟨lower, neg⟩ := exact_cut
  obtain ⟨a, ha⟩ := lower
  have member : Green46.IsCoveredByResidues 79 199 := by
    refine ⟨a, fun m hm => ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hm
    obtain ⟨p, bound, prime, hit⟩ := ha m lo hi
    exact ⟨p, bound, Nat.prime_def_lt'.mpr prime, hit⟩
  have greatest : ∀ y, Green46.IsCoveredByResidues 79 y → y ≤ 199 := by
    intro y cover
    by_contra too
    obtain ⟨b, hb⟩ := cover
    apply neg
    refine ⟨b, fun m lo hi => ?_⟩
    obtain ⟨p, bound, prime, hit⟩ := hb m (Finset.mem_Icc.mpr ⟨lo, by omega⟩)
    exact ⟨p, bound, Nat.prime_def_lt'.mp prime, hit⟩
  rw [Erdos687.Y]
  exact IsGreatest.csSup_eq ⟨member, fun y hy => greatest y hy⟩
end Wheel79
#print axioms Wheel79.canonical_exact_value
