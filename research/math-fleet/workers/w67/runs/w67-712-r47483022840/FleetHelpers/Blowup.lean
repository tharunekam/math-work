import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

namespace FleetHelpers.Blowup

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Lift an edge only when its vertices have distinct images.
This includes balanced blow-ups when the fibers of the map have equal size. -/
noncomputable def liftFamily [Fintype V] (f : V → W) (H : Finset (Finset W)) (r : ℕ) :
    Finset (Finset V) := by
  classical
  exact (univ.powersetCard r).filter fun e => Set.InjOn f (e : Set V) ∧ e.image f ∈ H

omit [DecidableEq W] in
/-- Every pair in a clique lies in one of its r-edges if 2 ≤ r ≤ k. -/
theorem injOn_clique_of_injOn_edges {f : V → W} {H : Finset (Finset V)}
    {r : ℕ} {S : Finset V} (hr : 2 ≤ r) (hk : r ≤ S.card)
    (hcl : S.powersetCard r ⊆ H) (hf : ∀ e ∈ H, Set.InjOn f (e : Set V)) :
    Set.InjOn f (S : Set V) := by
  intro x hx y hy hxy
  have hp : ({x, y} : Finset V) ⊆ S := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  obtain ⟨U, hpair, hsub, hcard⟩ := exists_subsuperset_card_eq hp (card_le_two.trans hr) hk
  exact hf U (hcl (mem_powersetCard.mpr ⟨hsub, hcard⟩))
    (hpair (by simp)) (hpair (by simp)) hxy

/-- A clique in a blow-up projects to a clique of the same size in the original family. -/
theorem clique_projects [Fintype V] (f : V → W) (H : Finset (Finset W)) {r k : ℕ}
    (hr : 2 ≤ r) (hk : r ≤ k)
    (hc : (liftFamily f H r).ContainsCompleteHypergraph r k) :
    H.ContainsCompleteHypergraph r k := by
  classical
  obtain ⟨S, hS, hcl⟩ := hc
  have hinj : Set.InjOn f (S : Set V) :=
    injOn_clique_of_injOn_edges hr (hS.symm ▸ hk) hcl
      (fun e he => (mem_filter.mp he).2.1)
  refine ⟨S.image f, (card_image_of_injOn hinj).trans hS, ?_⟩
  intro T hT
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  let U := S.filter (fun x => f x ∈ T)
  have hUS : U ⊆ S := filter_subset _ _
  have himage : U.image f = T := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hsub hy)
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hy⟩, rfl⟩
  have hiU : Set.InjOn f (U : Set V) := fun x hx y hy hxy => hinj (hUS hx) (hUS hy) hxy
  have hUcard : U.card = r := calc
    U.card = (U.image f).card := (card_image_of_injOn hiU).symm
    _ = r := by rw [himage, hcard]
  have hU := hcl (mem_powersetCard.mpr ⟨hUS, hUcard⟩)
  have himem : U.image f ∈ H := (mem_filter.mp hU).2.2
  rwa [himage] at himem

theorem liftFamily_clique_free [Fintype V] (f : V → W) (H : Finset (Finset W)) {r k : ℕ}
    (hr : 2 ≤ r) (hk : r ≤ k) (hH : ¬ H.ContainsCompleteHypergraph r k) :
    ¬ (liftFamily f H r).ContainsCompleteHypergraph r k :=
  fun hc => hH (clique_projects f H hr hk hc)

end FleetHelpers.Blowup
