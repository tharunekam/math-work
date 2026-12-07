import PinnedCoverDefinitions
import ErdosProblems.Erdos4Tilted

/-!
# Identifying the tilted covering maximum with the Formal Conjectures primorial height

Boris Alexeev formalized the tilted residue construction in the paper posted
by DottedCalculator and credited to GPT 5.6 Sol. That formalization gives a
covering bound at every sufficiently large real cutoff. The two catalog definitions
imported here are generated verbatim from the registered Formal Conjectures source.
-/

namespace W388TiltedTransfer

open Filter Erdos4.Tilted

theorem bounded_iff_catalog (z h : ℕ) :
    BoundedCover z h ↔ Green46.IsCoveredByResidues z h := by
  rw [boundedCover_iff_residues]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j hj => ?_⟩
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨p, prime, bound, same⟩ := ha j lo hi
    exact ⟨p, bound, prime, same⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, fun j lo hi => ?_⟩
    obtain ⟨p, bound, prime, same⟩ := ha j (Finset.mem_Icc.mpr ⟨lo,hi⟩)
    exact ⟨p, prime, bound, same⟩

/-- The donor's bounded search and the catalog's order-theoretic supremum agree exactly. -/
theorem maximum_eq_catalog (X : ℝ) : maximumCoverLength X = Erdos687.Y ⌊X⌋₊ := by
  let S : Set ℕ := {h | Green46.IsCoveredByResidues ⌊X⌋₊ h}
  have mem : maximumCoverLength X ∈ S :=
    (bounded_iff_catalog _ _).mp (maximumCoverLength_spec X)
  have bound : ∀ h ∈ S, h ≤ maximumCoverLength X := by
    intro h hh
    exact le_maximumCoverLength ((bounded_iff_catalog _ _).mpr hh)
  change maximumCoverLength X = sSup S
  exact le_antisymm (le_csSup ⟨_, bound⟩ mem) (csSup_le ⟨_, mem⟩ bound)

/-- The tilted lower bound along every natural cutoff for the literal registered height. -/
theorem canonical_tilted_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n * Real.log n / Real.log (Real.log (Real.log n)) ≤ (Erdos687.Y n : ℝ) := by
  obtain ⟨c, X₀, hc, donor⟩ := covering_theorem
  refine ⟨c, hc, ?_⟩
  have threshold : ∀ᶠ n : ℕ in atTop, X₀ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop X₀
  filter_upwards [threshold] with n hn
  have result := donor (n : ℝ) hn
  simpa only [maximum_eq_catalog, Nat.floor_natCast] using result

#print axioms Erdos4.Tilted.covering_theorem
#print axioms bounded_iff_catalog
#print axioms maximum_eq_catalog
#print axioms canonical_tilted_lower

end W388TiltedTransfer
