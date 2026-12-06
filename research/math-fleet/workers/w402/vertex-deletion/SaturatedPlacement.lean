import DegreeBudget

namespace W402.EdgeMinimal

open SimpleGraph

/-- A partial graph embedding gives a lower bound on the degree of each image. -/
theorem degree_of_embedding {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y)) (x : A) :
    F.degree x ≤ G.degree (f x) := by
  classical
  have incl : (F.neighborFinset x).map f ⊆ G.neighborFinset (f x) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  simpa only [Finset.card_map, card_neighborFinset_eq_degree] using Finset.card_le_card incl

/-- A saturated vertex has exactly its witnessed neighbors, including in
completions with additional vertices. -/
theorem neighbor_image_eq {A V : Type*} [Fintype A] [Fintype V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (x : A) (saturated : G.degree (f x) ≤ F.degree x) :
    (F.neighborFinset x).map f = G.neighborFinset (f x) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    exact (G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp hy))
  · simpa only [Finset.card_map, card_neighborFinset_eq_degree] using saturated

/-- The lost neighbors of a named vertex are exactly the lost neighbors in
the small pattern, provided all deleted vertices have saturated neighborhoods. -/
theorem lost_neighbors_of_image {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed : Finset A) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x) (y : A) :
    G.neighborFinset (f y) ∩ removed.map f = (F.neighborFinset y ∩ removed).map f := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨adj, inside⟩ := Finset.mem_inter.mp h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp inside
    have rev : f y ∈ G.neighborFinset (f x) :=
      (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
    rw [← neighbor_image_eq F G f edges x (saturated x hx)] at rev
    obtain ⟨u, hu, eq⟩ := Finset.mem_map.mp rev
    have uy : u = y := f.injective eq
    subst u
    have yx : F.Adj y x := ((F.mem_neighborFinset x y).mp hu).symm
    exact Finset.mem_map.mpr ⟨x, Finset.mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr yx, hx⟩, rfl⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨adj, inside⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (edges ((F.mem_neighborFinset _ _).mp adj)),
      Finset.mem_map.mpr ⟨x, inside, rfl⟩⟩

/-- A new, unnamed vertex loses no neighbor when a saturated set is deleted. -/
theorem no_loss_outside_image {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]
    (F : SimpleGraph A) [DecidableRel F.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : A ↪ V) (edges : ∀ {x y}, F.Adj x y → G.Adj (f x) (f y))
    (removed : Finset A) (saturated : ∀ x ∈ removed, G.degree (f x) ≤ F.degree x)
    (z : V) (outside : ∀ y, f y ≠ z) : G.neighborFinset z ∩ removed.map f = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨adj, inside⟩ := Finset.mem_inter.mp hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp inside
  have rev : z ∈ G.neighborFinset (f x) :=
    (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj).symm
  rw [← neighbor_image_eq F G f edges x (saturated x hx)] at rev
  obtain ⟨y, _, eq⟩ := Finset.mem_map.mp rev
  exact outside y eq

#print axioms degree_of_embedding
#print axioms neighbor_image_eq
#print axioms lost_neighbors_of_image
#print axioms no_loss_outside_image

end W402.EdgeMinimal
