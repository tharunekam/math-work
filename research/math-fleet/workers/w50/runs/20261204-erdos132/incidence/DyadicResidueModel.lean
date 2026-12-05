import GaussianLatticeRare
import DyadicCongruence

namespace Erdos132.DyadicResidueModel

open Erdos132.PlanarGram Erdos132.GaussianDyadic
open OMA.S_erdos_132 (rareDistances)

/-- One finite dyadic precision suffices. Equal real lengths need only
give congruent squared norms, and each nonzero edge must be visible. -/
theorem of_residues (A : Finset Plane) (site : Plane → Site) (depth : ℕ)
    (visible : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (2 : ℤ)^depth ∣ normSq (site x) (site y))
    (agree : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, dist x y = dist u v →
      normSq (site x) (site y) ≡ normSq (site u) (site v) [ZMOD (2 : ℤ)^depth]) :
    A.card ≤ 2^(rareDistances A).card := by
  classical
  have lift (d : ℝ) : ∃ g : ℕ, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = d →
      g = padicValInt 2 (normSq (site x) (site y)) := by
    by_cases h : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ dist u v = d
    · obtain ⟨u,hu,v,hv,ne,edge⟩ := h
      refine ⟨padicValInt 2 (normSq (site u) (site v)), ?_⟩
      intro x hx y hy _ same
      exact DyadicCongruence.same_grade (agree u hu v hv x hx y hy (edge.trans same.symm))
        (visible u hu v hv ne)
    · exact ⟨0, fun x hx y hy ne same => (h ⟨x,hx,y,hy,ne,same⟩).elim⟩
  apply DyadicRare.card_le_two_pow_rare_of_bipartite_blocks A (fun d => (lift d).choose)
    (fun k x => address k (site x)) (fun k x => bitAt k (site x))
  intro x hx y hy ne k
  rw [(lift (dist x y)).choose_spec x hx y hy ne rfl]
  apply grade_iff
  intro h
  apply visible x hx y hy ne
  rw [h]
  exact dvd_zero _

end Erdos132.DyadicResidueModel

#print axioms Erdos132.DyadicResidueModel.of_residues
