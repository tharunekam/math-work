import EdgeMinimal
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace W402.EdgeMinimal

open SimpleGraph

private def nearEither {V : Type*} (G : SimpleGraph V) (a b x : V) : Prop :=
  x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x

private theorem lift_short_walk {V : Type*} {G H : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (short : p.length ≤ 4)
    (keep : ∀ {x y}, G.Adj x y → nearEither G a b x → H.Adj x y) :
    ∃ q : H.Walk a b, q.length = p.length := by
  cases p with
  | nil => exact ⟨.nil, rfl⟩
  | cons first tail =>
    cases tail with
    | nil => exact ⟨.cons (keep first (Or.inl rfl)) .nil, rfl⟩
    | cons second tail =>
      cases tail with
      | nil =>
        exact ⟨.cons (keep first (Or.inl rfl))
          (.cons (keep second (Or.inr (Or.inr (Or.inl first)))) .nil), rfl⟩
      | cons third tail =>
        cases tail with
        | nil =>
          exact ⟨.cons (keep first (Or.inl rfl))
            (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
            (.cons (keep third.symm (Or.inr (Or.inl rfl))).symm .nil)), rfl⟩
        | cons fourth tail =>
          cases tail with
          | nil =>
            exact ⟨.cons (keep first (Or.inl rfl))
              (.cons (keep second (Or.inr (Or.inr (Or.inl first))))
              (.cons (keep third.symm (Or.inr (Or.inr (Or.inr fourth.symm)))).symm
              (.cons (keep fourth.symm (Or.inr (Or.inl rfl))).symm .nil))), rfl⟩
          | cons fifth tail =>
            simp only [Walk.length_cons] at short
            omega

/-- If the degree quota is met exactly at both endpoints and all their neighbors,
a quota-preserving spanning subgraph preserves every endpoint distance at most four. -/
theorem short_dist_of_quotas {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (sub : H ≤ G) (quota : V → ℕ) (a b : V)
    (lower : ∀ x, quota x ≤ Nat.card (H.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    H.Reachable a b ∧ H.dist a b = G.dist a b := by
  obtain ⟨p, hp⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := lift_short_walk (H := H) p (hp.le.trans short) (by
    intro x y edge hx
    have subset : H.neighborSet x ⊆ G.neighborSet x := fun _ adj => sub adj
    have card : (G.neighborSet x).ncard ≤ (H.neighborSet x).ncard := by
      change Nat.card (G.neighborSet x) ≤ Nat.card (H.neighborSet x)
      exact (shell x hx).le.trans (lower x)
    have eq := Set.eq_of_subset_of_ncard_le subset card
    change y ∈ H.neighborSet x
    rw [eq]
    exact edge)
  exact ⟨q.reachable, le_antisymm ((dist_le q).trans_eq (hq.trans hp))
    (Reachable.dist_anti sub q.reachable)⟩

/-- The graph at distance at most four can be thinned so that its high vertices
are independent, while preserving the distance and the prescribed degree bounds. -/
theorem independent_high_at_short_distance {V : Type*} [Fintype V] (G : SimpleGraph V)
    (quota : V → ℕ) (a b : V) (bounded : ∀ x, quota x ≤ 3)
    (feasible : ∀ x, quota x ≤ Nat.card (G.neighborSet x))
    (shell : ∀ x, x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x →
      Nat.card (G.neighborSet x) = quota x)
    (reach : G.Reachable a b) (short : G.dist a b ≤ 4) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, quota x ≤ Nat.card (H.neighborSet x)) ∧
      H.Reachable a b ∧ H.dist a b = G.dist a b ∧
      ∀ x y, H.Adj x y → 4 ≤ Nat.card (H.neighborSet x) →
        4 ≤ Nat.card (H.neighborSet y) → False := by
  obtain ⟨H, sub, keeps, independent⟩ := independent_high_vertices G quota bounded feasible
  have ⟨joined, distance⟩ := short_dist_of_quotas sub quota a b keeps shell reach short
  exact ⟨H, sub, keeps, joined, distance, independent⟩

#print axioms short_dist_of_quotas
#print axioms independent_high_at_short_distance

end W402.EdgeMinimal
