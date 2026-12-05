import Mathlib.Topology.Algebra.Ring.Real
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Transfer a maximum over a finite 3-graph representation to the catalogue's
extremal number. The predicate below is the literal set-of-triples formulation
used by Jeong, Park, Im, Lee and Yang in `taeyool/tetrahedron-turan`. -/

namespace FleetHelpers.CertificateBridge

/-- Four vertices span every one of their triples. -/
def spansTetrahedron {n : ℕ} (E : Finset (Finset (Fin n))) : Prop :=
  ∃ S : Finset (Fin n), S.card = 4 ∧ ∀ t ⊆ S, t.card = 3 → t ∈ E

theorem spansTetrahedron_iff {n : ℕ} (E : Finset (Finset (Fin n))) :
    spansTetrahedron E ↔ E.ContainsCompleteHypergraph 3 4 := by
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨S, hS, ?_⟩
    intro t ht
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
    exact h t hsub hcard
  · rintro ⟨S, hS, h⟩
    exact ⟨S, hS, fun t ht hcard => h (Finset.mem_powersetCard.mpr ⟨ht, hcard⟩)⟩

/-- A representation covering all 3-uniform families gives exactly the registered
maximum. The last two premises are the ordinary upper-bound and attainment
properties of its maximum; the representation can have redundant encodings. -/
theorem cliqueExtremalNumber_eq_edge_max {n M : ℕ} {G : Type*}
    (edges : G → Finset (Finset (Fin n)))
    (uniform : ∀ g, (edges g).IsUniform 3)
    (realize : ∀ E : Finset (Finset (Fin n)), E.IsUniform 3 → ∃ g, edges g = E)
    (upper : ∀ g, ¬ spansTetrahedron (edges g) → (edges g).card ≤ M)
    (attains : ∃ g, ¬ spansTetrahedron (edges g) ∧ (edges g).card = M) :
    Hypergraph.cliqueExtremalNumber n 3 4 = M := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro E hE
    simp only [Finset.mem_filter] at hE
    obtain ⟨hsub, hfree⟩ := hE
    have hu : E.IsUniform 3 := fun t ht =>
      (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hsub ht)).2
    obtain ⟨g, hg⟩ := realize E hu
    have hf : ¬ spansTetrahedron (edges g) := by
      rw [hg, spansTetrahedron_iff]
      exact hfree
    simpa only [hg] using upper g hf
  · obtain ⟨g, hfree, hM⟩ := attains
    rw [← hM]
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr ?_, fun h => hfree ((spansTetrahedron_iff _).mpr h)⟩
    intro t ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, uniform g t ht⟩

/-- Pointwise identification of the finite maxima preserves their limiting density. -/
theorem density_eq_of_edge_max (M : ℕ → ℕ)
    (ident : ∀ n, Hypergraph.cliqueExtremalNumber n 3 4 = M n) :
    Filter.limUnder Filter.atTop
      (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / (n.choose 3 : ℝ)) =
      Filter.limUnder Filter.atTop (fun n : ℕ => (M n : ℝ) / (n.choose 3 : ℝ)) := by
  simp only [ident]

end FleetHelpers.CertificateBridge
