import W868Draft.NineEdgeColour
import W868Draft.TriangleRealization
import W868Draft.WidthTwoFiveTemplate

set_option autoImplicit false
set_option warningAsError true

namespace W868.WidthTwoMinimum

open SimpleGraph W868.TriangleRealization

/-- Each possible edge prescribes 0 and 1 on two increasing coordinates. -/
structure Template (n m : ℕ) where
  graph : SimpleGraph (Fin n)
  roles : Fin n → Fin n → Fin m × Fin m
  symmetric : ∀ i j, roles i j = roles j i
  ordered : ∀ i j, graph.Adj i j → (roles i j).1 < (roles i j).2

variable {n m : ℕ}

def Template.Active (T : Template n m) (p : Fin m → Bool) (i j : Fin n) : Prop :=
  T.graph.Adj i j ∧ p (T.roles i j).1 = false ∧ p (T.roles i j).2 = true

def Template.AvoidsFour (T : Template n m) : Prop :=
  ∀ p i j k l, T.Active p i j → T.Active p i k → T.Active p i l →
    T.Active p j k → T.Active p j l → T.Active p k l → False

/-- A single target edge map must realize each triangle that is active for
at least one assignment. Distinct source edges may have identical images. -/
def Template.JointlyRealizable (T : Template n m) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (edge : Fin n → Fin n → Finset V),
    G.CliqueFree 4 ∧ (∀ i j, edge i j = edge j i) ∧
    ∀ p i j k, T.Active p i j → T.Active p i k → T.Active p j k →
      RepresentsFace G (edge i j) (edge i k) (edge j k)

def obstructionSizes : Set ℕ :=
  {a | ∃ (n m : ℕ) (T : Template n m),
    Nat.card T.graph.edgeSet = a ∧ T.AvoidsFour ∧ ¬T.JointlyRealizable}

private def side (c : Fin 3) := Finset.univ.erase c

private theorem rainbow_face (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    RepresentsFace (⊤ : SimpleGraph (Fin 3)) (side a) (side b) (side c) := by
  have triangle : (⊤ : SimpleGraph (Fin 3)).IsNClique 3 Finset.univ := by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    exact is3Clique_triple_iff.mpr (by decide)
  have mem : ∀ d : Fin 3, side d ∈ (Finset.univ : Finset (Fin 3)).powersetCard 2 := by decide
  have inj : ∀ i j : Fin 3, i ≠ j → side i ≠ side j := by decide
  exact ⟨Finset.univ, triangle, mem a, mem b, mem c, inj _ _ ab, inj _ _ ac, inj _ _ bc⟩

theorem nine_edges_realizable (T : Template n m) (h : Nat.card T.graph.edgeSet ≤ 9) :
    T.JointlyRealizable := by
  obtain ⟨f, symm, proper⟩ := W868.NineEdgeColour.folds_all_triangles T.graph h
  have free : (⊤ : SimpleGraph (Fin 3)).CliqueFree 4 := by
    intro t ht
    have le := Finset.card_le_univ t
    rw [Fintype.card_fin, ht.card_eq] at le
    omega
  refine ⟨Fin 3, ⊤, fun i j => side (f i j), free, fun i j => congrArg side (symm i j), ?_⟩
  intro p i j k ij ik jk
  obtain ⟨a, b, c⟩ := proper i j k ij.1 jk.1 ik.1.symm
  rw [symm k i] at b c
  exact rainbow_face _ _ _ c.symm a b.symm

def five : Template 5 7 where
  graph := ⊤
  roles i j := WidthTwoFive.roles (WidthTwoFive.label i j)
  symmetric i j := congrArg WidthTwoFive.roles (WidthTwoFive.label_symm i j)
  ordered i j _ := WidthTwoFive.roles_in_order (WidthTwoFive.label i j)

theorem five_obstructs : five.AvoidsFour ∧ ¬five.JointlyRealizable := by
  refine ⟨WidthTwoFive.no_four, ?_⟩
  rintro ⟨V, G, edge, free, _, realize⟩
  apply k5_triangles_force_k4 G edge _ free
  intro i j k ij jk
  obtain ⟨a, b, c⟩ := WidthTwoFive.all_triangles i j k ij.ne (ij.trans jk).ne jk.ne
  exact realize (WidthTwoFive.trianglePoint i j k) i j k a b c

/-- Exactly ten possible edges are necessary and sufficient for failure of
joint K4-free triangle realization in a finite mixed width-two template. -/
theorem least_obstruction : IsLeast obstructionSizes 10 := by
  constructor
  · refine ⟨5, 7, five, ?_, five_obstructs⟩
    change Nat.card (⊤ : SimpleGraph (Fin 5)).edgeSet = 10
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  · rintro a ⟨n, m, T, count, _, obstructs⟩
    by_contra small
    have bound : Nat.card T.graph.edgeSet ≤ 9 := by omega
    exact obstructs (nine_edges_realizable T bound)

end W868.WidthTwoMinimum

#print axioms W868.WidthTwoMinimum.nine_edges_realizable
#print axioms W868.WidthTwoMinimum.five_obstructs
#print axioms W868.WidthTwoMinimum.least_obstruction
