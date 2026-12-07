import FleetHelpers.BlowupDensity
import FleetHelpers.Density

namespace FleetHelpers.FiniteEdgeModels

open Finset Filter
open scoped Topology

/-- The finite-set clique predicate used by the independent tetrahedron certificate. -/
def hasClique {n : ℕ} (H : Finset (Finset (Fin n))) (r k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧ ∀ t ⊆ S, t.card = r → t ∈ H

theorem hasClique_iff {n r k : ℕ} {H : Finset (Finset (Fin n))} :
    hasClique H r k ↔ H.ContainsCompleteHypergraph r k := by
  constructor
  · rintro ⟨S, hcard, hall⟩
    refine ⟨S, hcard, ?_⟩
    intro t ht
    obtain ⟨hsub, hr⟩ := mem_powersetCard.mp ht
    exact hall t hsub hr
  · rintro ⟨S, hcard, hall⟩
    exact ⟨S, hcard, fun t hsub hr => hall (mem_powersetCard.mpr ⟨hsub, hr⟩)⟩

/-- Literal labelled edge-set models give exactly the registered finite extremal number.
The representatives may repeat, and the argument uses neither a chosen enumeration nor a
relabeling quotient. -/
theorem extremal_eq {n r k : ℕ} (hrk : r ≤ k) {α : Type*}
    (edges : α → Finset (Finset (Fin n))) (bound : ℕ)
    (uniform : ∀ G, (edges G).IsUniform r)
    (covers : ∀ H : Finset (Finset (Fin n)), H.IsUniform r → ∃ G, edges G = H)
    (upper : ∀ G, ¬ hasClique (edges G) r k → (edges G).card ≤ bound)
    (attained : ∃ G, ¬ hasClique (edges G) r k ∧ (edges G).card = bound) :
    Hypergraph.cliqueExtremalNumber n r k = bound := by
  apply le_antisymm
  · obtain ⟨H, hu, hf, hcard⟩ := exists_cliqueExtremalNumber_family n hrk
    obtain ⟨G, he⟩ := covers H hu
    rw [← hcard, ← he]
    apply upper
    intro h
    exact hf (he ▸ hasClique_iff.mp h)
  · obtain ⟨G, hg, hcard⟩ := attained
    rw [← hcard]
    exact Blowup.card_le_extremal_of_equiv (Equiv.refl (Fin n)) (edges G) (uniform G)
      (fun h => hg (hasClique_iff.mpr h))

/-- Transfer a finite-model density theorem by an exact equality of counts at every size. -/
theorem limit_eq {r k : ℕ} {ex : ℕ → ℕ} {a b : ℝ}
    (counts : ∀ n, Hypergraph.cliqueExtremalNumber n r k = ex n)
    (ha : Erdos712.HasDensity k r a)
    (hb : Tendsto (fun n : ℕ => (ex n : ℝ) / (n.choose r : ℝ)) atTop (𝓝 b)) :
    a = b := by
  apply Erdos712.density_unique ha
  simpa only [Erdos712.HasDensity, Erdos712.edgeDensity, counts] using hb

end FleetHelpers.FiniteEdgeModels
