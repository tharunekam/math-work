import FormalConjectures.ErdosProblems.«687»

/-! # Lower bounds from explicit prime residue covers

An explicit cover remains available when the prime cutoff increases.
The supremum in the canonical definition of Y is bounded by the primorial. -/

namespace Fleet687.PublishedLower

theorem lower_of_cover {level x y : ℕ} (hx : level ≤ x)
    (h : Green46.IsCoveredByResidues level y) : y ≤ Erdos687.Y x := by
  obtain ⟨residue, cover⟩ := h
  have coverAtX : Green46.IsCoveredByResidues x y := by
    refine ⟨residue, fun n hn => ?_⟩
    obtain ⟨p, bound, prime, hit⟩ := cover n hn
    exact ⟨p, bound.trans hx, prime, hit⟩
  change y ≤ sSup {k : ℕ | Green46.IsCoveredByResidues x k}
  exact le_csSup (s := {k : ℕ | Green46.IsCoveredByResidues x k})
    ⟨primorial x, fun _ hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩ coverAtX

#print axioms lower_of_cover

end Fleet687.PublishedLower
