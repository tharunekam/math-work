import W868Draft.CoverableFamily

namespace W868

open SimpleGraph

private theorem cover_of_triangle_free {V : Type*} (G : SimpleGraph V) (h : G.CliqueFree 3) :
    Erdos595.IsCountableUnionOfTriangleFree G :=
  ⟨fun _ => G, fun _ => h, by simp⟩

/-- Vertices outside all the listed centers and all their open neighborhoods. -/
def outsideClosedNeighborhoods {I V : Type*} (G : SimpleGraph V) (center : I → V) : Set V :=
  {x | ∀ i, x ≠ center i ∧ ¬ G.Adj (center i) x}

private def taggedNeighborhoodCode {I : Type*} (code : I ↪ (ℕ → Bool)) :
    Option (I × Bool) → ℕ → Bool
  | none, _ => false
  | some _, 0 => true
  | some p, 1 => p.2
  | some p, n + 2 => code p.1 n

private def neighborhoodEmbedding {I : Type*} (code : I ↪ (ℕ → Bool)) :
    Option (I × Bool) ↪ (ℕ → Bool) where
  toFun := taggedNeighborhoodCode code
  inj' := by
    intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases (show false = true from congrFun eq 0)
    | some a =>
      cases b with
      | none => cases (show true = false from congrFun eq 0)
      | some b =>
        rcases a with ⟨i, s⟩
        rcases b with ⟨j, t⟩
        have ij : i = j := code.injective (funext fun n => congrFun eq (n + 2))
        have st : s = t := congrFun eq 1
        cases ij
        cases st
        rfl

private theorem neighborhood_triangle_free {V : Type*} (G : SimpleGraph V)
    (free : G.CliqueFree 4) (v : V) : (G.induce (G.neighborSet v)).CliqueFree 3 := by
  have whole : G.CliqueFreeOn Set.univ (3 + 1) := by simpa using free
  have common : G.CliqueFreeOn (Set.univ ∩ G.neighborSet v) 3 :=
    SimpleGraph.CliqueFreeOn.of_succ (G := G) whole (Set.mem_univ v)
  exact (G.cliqueFree_induce_iff _ _).mpr (by simpa only [Set.univ_inter] using common)

/-- Deleting the closed neighborhoods of any family of at most continuum
many vertices preserves the countable triangle-Ramsey property. -/
theorem outside_closed_neighborhoods_ramsey {I V : Type*} (G : SimpleGraph V)
    (free : G.CliqueFree 4) (hard : ¬ Erdos595.IsCountableUnionOfTriangleFree G)
    (center : I → V) (code : I ↪ (ℕ → Bool)) :
    ¬ Erdos595.IsCountableUnionOfTriangleFree (G.induce (outsideClosedNeighborhoods G center)) := by
  intro residual
  let part : Option (I × Bool) → Set V
    | none => outsideClosedNeighborhoods G center
    | some (i,false) => {center i}
    | some (i,true) => G.neighborSet (center i)
  apply hard
  apply cover_of_coverable_family G part (neighborhoodEmbedding code)
  · intro x
    by_cases h : ∃ i, x = center i
    · obtain ⟨i, eq⟩ := h
      exact ⟨some (i,false), eq⟩
    by_cases a : ∃ i, G.Adj (center i) x
    · obtain ⟨i, adj⟩ := a
      exact ⟨some (i,true), adj⟩
    exact ⟨none, fun i => ⟨fun eq => h ⟨i,eq⟩, fun adj => a ⟨i,adj⟩⟩⟩
  · intro k
    cases k with
    | none => exact residual
    | some k =>
      rcases k with ⟨i, s⟩
      cases s with
      | false =>
        apply cover_of_triangle_free
        change (G.induce ({center i} : Set V)).CliqueFree 3
        rw [G.cliqueFree_induce_iff]
        simp
      | true =>
        exact cover_of_triangle_free _
          (neighborhood_triangle_free G free (center i))

end W868

#print axioms W868.outside_closed_neighborhoods_ramsey
