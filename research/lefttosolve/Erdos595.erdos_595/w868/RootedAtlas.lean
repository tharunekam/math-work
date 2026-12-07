import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.RootedAtlas
open SimpleGraph

universe u v w
variable {V : Type u} {I : Type v}

structure Chart (V : Type u) where
  root : V
  dom : Set V
  own : root ∈ dom
  G : SimpleGraph V

def Agree (p q : Chart V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ p.dom → b ∈ p.dom → a ∈ q.dom → b ∈ q.dom →
    (p.G.Adj a b ↔ q.G.Adj a b)

def Forward [LinearOrder V] (p q : Chart V) : Prop :=
  p.root < q.root ∧ p.root ∈ q.dom ∧ q.G.Adj p.root q.root

def atlas [LinearOrder V] (c : I → Chart V) : SimpleGraph I where
  Adj i j := Agree (c i) (c j) ∧ (Forward (c i) (c j) ∨ Forward (c j) (c i))
  symm := ⟨by
    rintro i j ⟨agreement, direction⟩
    refine ⟨?_, direction.symm⟩
    intro a b aj bj ai bi
    exact (agreement ai bi aj bj).symm⟩
  loopless := ⟨by
    rintro i ⟨_, direction⟩
    exact direction.elim (fun h => (lt_irrefl _) h.1) (fun h => (lt_irrefl _) h.1)⟩

/-- All edges of a nonempty finite clique in an atlas occur simultaneously
in the local graph at a vertex of largest root. -/
theorem clique_in_one_chart [LinearOrder V] (c : I → Chart V)
    {J : Type w} [Fintype J] [Nonempty J] (f : J → I)
    (edge : ∀ i j, i ≠ j → (atlas c).Adj (f i) (f j)) :
    ∃ k : J, ∀ i j : J, i ≠ j → (c (f k)).G.Adj (c (f i)).root (c (f j)).root := by
  classical
  obtain ⟨k, _, top⟩ := Finset.univ.exists_max_image (fun i : J => (c (f i)).root)
    Finset.univ_nonempty
  have member (i : J) : (c (f i)).root ∈ (c (f k)).dom := by
    by_cases eq : i = k
    · subst i
      exact (c (f k)).own
    · rcases (edge i k eq).2 with h | h
      · exact h.2.1
      · exact ((not_lt_of_ge (top i (Finset.mem_univ _))) h.1).elim
  have agrees (i : J) : Agree (c (f i)) (c (f k)) := by
    by_cases eq : i = k
    · subst i
      intro a b _ _ _ _
      exact Iff.rfl
    · exact (edge i k eq).1
  refine ⟨k, ?_⟩
  intro i j neq
  rcases (edge i j neq).2 with h | h
  · exact ((agrees j) h.2.1 (c (f j)).own (member i) (member j)).1 h.2.2
  · exact (((agrees i) h.2.1 (c (f i)).own (member j) (member i)).1 h.2.2).symm

/-- This applies to K4 and, without a different construction, to any
nonempty forbidden finite clique. -/
theorem atlas_cliqueFree [LinearOrder V] (c : I → Chart V) (n : ℕ)
    (free : ∀ i, (c i).G.CliqueFree (n + 1)) : (atlas c).CliqueFree (n + 1) := by
  by_contra bad
  obtain ⟨h⟩ := (not_cliqueFree_iff_top_isContained (n + 1)).mp bad
  let f : Fin (n + 1) → I := h
  have edge (i j : Fin (n + 1)) (ne : i ≠ j) : (atlas c).Adj (f i) (f j) :=
    h.toHom.map_rel' ne
  obtain ⟨k, inside⟩ := clique_in_one_chart c f edge
  let copy : (completeGraph (Fin (n + 1))).Copy (c (f k)).G := {
    toHom := ⟨fun i => (c (f i)).root, fun {i j} a => inside i j a⟩
    injective' := by
      intro i j eq
      by_contra ne
      exact (inside i j ne).ne eq }
  exact ((not_cliqueFree_iff_top_isContained (n + 1)).mpr ⟨copy⟩) (free (f k))

/-- If each closed earlier neighbourhood has a chart representing the
induced graph on it, the global graph embeds as an *induced* subgraph. -/
theorem realize [LinearOrder V] (c : I → Chart V) (G : SimpleGraph V)
    (selectChart : V → I) (root_eq : ∀ x, (c (selectChart x)).root = x)
    (past : ∀ {x y}, x < y → G.Adj x y → x ∈ (c (selectChart y)).dom)
    (faithful : ∀ (z : V) {x y : V}, x ∈ (c (selectChart z)).dom → y ∈ (c (selectChart z)).dom →
      ((c (selectChart z)).G.Adj x y ↔ G.Adj x y)) :
    ∃ f : V ↪ I, ∀ x y, (atlas c).Adj (f x) (f y) ↔ G.Adj x y := by
  have own (x : V) : x ∈ (c (selectChart x)).dom := by
    simpa only [root_eq] using (c (selectChart x)).own
  have agree (x y : V) : Agree (c (selectChart x)) (c (selectChart y)) := by
    intro a b ax bx ay byy
    exact (faithful x ax bx).trans (faithful y ay byy).symm
  have dir (x y : V) (lt : x < y) (a : G.Adj x y) : Forward (c (selectChart x)) (c (selectChart y)) := by
    have m := past lt a
    simpa only [Forward, root_eq] using
      (show x < y ∧ x ∈ (c (selectChart y)).dom ∧ (c (selectChart y)).G.Adj x y from
        ⟨lt, m, (faithful y m (own y)).2 a⟩)
  have read (x y : V) (d : Forward (c (selectChart x)) (c (selectChart y))) : G.Adj x y := by
    have h : x < y ∧ x ∈ (c (selectChart y)).dom ∧ (c (selectChart y)).G.Adj x y := by
      simpa only [Forward, root_eq] using d
    exact (faithful y h.2.1 (own y)).1 h.2.2
  refine ⟨⟨selectChart, ?_⟩, ?_⟩
  · intro x y h
    exact (root_eq x).symm.trans ((congrArg (fun i => (c i).root) h).trans (root_eq y))
  · intro x y
    change (atlas c).Adj (selectChart x) (selectChart y) ↔ G.Adj x y
    constructor
    · intro a
      exact a.2.elim (read x y) (fun d => (read y x d).symm)
    · intro a
      refine ⟨agree x y, ?_⟩
      rcases lt_or_gt_of_ne a.ne with lt | lt
      · exact Or.inl (dir x y lt a)
      · exact Or.inr (dir y x lt a.symm)

#print axioms clique_in_one_chart
#print axioms atlas_cliqueFree
#print axioms realize
end W868.RootedAtlas
