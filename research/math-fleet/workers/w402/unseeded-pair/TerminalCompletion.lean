import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card

/-! A completed positive graph on named vertices is induced whenever actual
vertices of degree at least four are independent and the marks are saturated. -/
namespace W402.TerminalCompletion
open SimpleGraph

theorem degree_lt_of_new_neighbor {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph A) [DecidableRel G.Adj] (H : SimpleGraph B) [DecidableRel H.Adj]
    (f : A ↪ B) (copy : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (x : A) (z : B) (newEdge : H.Adj (f x) z) (fresh : ∀ y, G.Adj x y → f y ≠ z) :
    G.degree x < H.degree (f x) := by
  have missing : z ∉ (G.neighborFinset x).map f := by
    intro hz
    obtain ⟨y,member,equal⟩ := Finset.mem_map.mp hz
    exact fresh y ((G.mem_neighborFinset x y).mp member) equal
  have sub : insert z ((G.neighborFinset x).map f) ⊆ H.neighborFinset (f x) := by
    intro w member
    rcases Finset.mem_insert.mp member with rfl | old
    · exact (H.mem_neighborFinset _ _).mpr newEdge
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp old
      exact (H.mem_neighborFinset _ _).mpr (copy _ _ ((G.mem_neighborFinset _ _).mp hy))
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem missing,Finset.card_map,G.card_neighborFinset_eq_degree,
    H.card_neighborFinset_eq_degree] at count
  exact count

theorem induced_on_terminal {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph A) [DecidableRel G.Adj] (H : SimpleGraph B) [DecidableRel H.Adj]
    (f : A ↪ B) (copy : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (saturated_or_large : ∀ x, H.degree (f x) ≤ G.degree x ∨ 3 ≤ G.degree x)
    (independent : ∀ u v, H.Adj u v → 4 ≤ H.degree u → 4 ≤ H.degree v → False)
    (x y : A) : H.Adj (f x) (f y) ↔ G.Adj x y := by
  refine ⟨?_,copy _ _⟩
  intro actual
  apply Classical.byContradiction
  intro absent
  have rise (u v : A) (edge : H.Adj (f u) (f v)) (lost : ¬ G.Adj u v) :
      4 ≤ H.degree (f u) := by
    have more := degree_lt_of_new_neighbor G H f copy u (f v) edge (by
      intro w hw equal
      exact lost (f.injective equal ▸ hw))
    rcases saturated_or_large u with saturated | large <;> omega
  exact independent _ _ actual (rise x y actual absent)
    (rise y x actual.symm (fun edge => absent edge.symm))

theorem outside_has_degree_three {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (G : SimpleGraph A) [DecidableRel G.Adj] (H : SimpleGraph B) [DecidableRel H.Adj]
    (f : A ↪ B) (copy : ∀ u v, G.Adj u v → H.Adj (f u) (f v))
    (saturated_or_large : ∀ x, H.degree (f x) ≤ G.degree x ∨ 3 ≤ G.degree x)
    (independent : ∀ u v, H.Adj u v → 4 ≤ H.degree u → 4 ≤ H.degree v → False)
    (z : B) (outside : ∀ x, f x ≠ z) (few : Fintype.card B ≤ Fintype.card A + 2)
    (lower : 3 ≤ H.degree z) : H.degree z = 3 := by
  have neighbor : ∃ x, H.Adj z (f x) := by
    apply Classical.byContradiction
    intro no
    let named : Finset B := Finset.univ.map f
    have subset : H.neighborFinset z ⊆ namedᶜ := by
      intro w member
      apply Finset.mem_compl.mpr
      intro present
      obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp present
      exact no ⟨x,(H.mem_neighborFinset _ _).mp member⟩
    have count := Finset.card_le_card subset
    rw [H.card_neighborFinset_eq_degree,Finset.card_compl] at count
    have size : named.card = Fintype.card A := by simp only [named,Finset.card_map,Finset.card_univ]
    rw [size] at count
    omega
  obtain ⟨x,adj⟩ := neighbor
  have more := degree_lt_of_new_neighbor G H f copy x z adj.symm (fun y _ => outside y)
  have high : 4 ≤ H.degree (f x) := by
    rcases saturated_or_large x with saturated | large <;> omega
  have below : ¬ 4 ≤ H.degree z := fun above => independent z (f x) adj above high
  omega

end W402.TerminalCompletion
#print axioms W402.TerminalCompletion.degree_lt_of_new_neighbor
#print axioms W402.TerminalCompletion.induced_on_terminal
#print axioms W402.TerminalCompletion.outside_has_degree_three
