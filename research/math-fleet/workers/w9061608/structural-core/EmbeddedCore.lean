import Structural

namespace W9061608.StructuralCore
open SimpleGraph W402.LongestPath W402.LongestPath.Fixed

def HasCore {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (K : SimpleGraph X) (_ : DecidableRel K.Adj) (a b : X),
    K ⊑ G ∧ a ≠ b ∧ K.degree a = 2 ∧ K.degree b = 2 ∧ (∀ v, 2 ≤ K.degree v) ∧
    (∀ v, K.degree v = 2 → v = a ∨ v = b) ∧
    (∀ u v, K.degree u = 2 → K.degree v = 2 → ¬ K.Adj u v) ∧
    (∀ u v, K.degree u = 2 → K.Adj u v → K.degree v ≤ 3) ∧
    (∀ u v, 4 ≤ K.degree u → 4 ≤ K.degree v → ¬ K.Adj u v)

theorem HasCore.mono {X Y : Type} {K : SimpleGraph X} {G : SimpleGraph Y}
    (sub : K ⊑ G) (holds : HasCore K) : HasCore G := by
  obtain ⟨T,ft,J,dj,a,b,copy,props⟩ := holds
  exact ⟨T,ft,J,dj,a,b,copy.trans sub,props⟩

private def coreProperty : Property where
  holds := HasCore
  upward := HasCore.mono

theorem embedded_core {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (few : M.card ≤ 2)
    (floor : ∀ z, 2 ≤ G.degree z) (ordinary : ∀ z ∉ M, 3 ≤ G.degree z) : HasCore G := by
  classical
  change coreProperty.holds G
  apply suffices_on_normalized_graphs (P := coreProperty) ?_ V G M many few floor ordinary
  intro X _ H _ a b _ distinct apart atA atB _ ordinaryH nearH
  change HasCore H
  let quota (vertex : X) := if vertex = a ∨ vertex = b then 2 else 3
  have count_degree (graph : SimpleGraph X) [DecidableRel graph.Adj] (vertex : X) :
      Nat.card (graph.neighborSet vertex) = graph.degree vertex := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have bounded (vertex : X) : quota vertex ≤ 3 := by
    dsimp only [quota]
    split <;> decide
  have feasible (vertex : X) : quota vertex ≤ Nat.card (H.neighborSet vertex) := by
    rw [count_degree]
    by_cases marked : vertex = a ∨ vertex = b
    · rw [show quota vertex = 2 from if_pos marked]
      rcases marked with rfl | rfl
      · exact atA.ge
      · exact atB.ge
    · have otherA : vertex ≠ a := fun same => marked (Or.inl same)
      have otherB : vertex ≠ b := fun same => marked (Or.inr same)
      simpa only [quota, if_neg marked] using ordinaryH vertex otherA otherB
  obtain ⟨K, sub, keeps, independent⟩ :=
    W402.EdgeMinimal.independent_high_vertices H quota bounded feasible
  have minimum (vertex : X) : quota vertex ≤ K.degree vertex := by
    simpa only [count_degree] using keeps vertex
  have floorK (vertex : X) : 2 ≤ K.degree vertex := by
    have lower := minimum vertex
    dsimp only [quota] at lower
    split at lower <;> omega
  have ordinaryK (vertex : X) (otherA : vertex ≠ a) (otherB : vertex ≠ b) :
      3 ≤ K.degree vertex := by
    simpa only [quota, if_neg (not_or.mpr ⟨otherA, otherB⟩)] using minimum vertex
  have exceptional (x : X) (two : K.degree x = 2) : x = a ∨ x = b :=
    two_is_exception ordinaryK two
  have separated (x y : X) (hx : K.degree x = 2) (hy : K.degree y = 2) : ¬ K.Adj x y := by
    rcases exceptional x hx with ex | ex <;> rcases exceptional y hy with ey | ey
    · simpa only [ex, ey] using K.loopless.irrefl a
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge))
    · intro edge
      exact apart (sub (by simpa only [ex, ey] using edge.symm))
    · simpa only [ex, ey] using K.loopless.irrefl b
  have near (x y : X) (hx : K.degree x = 2) (edge : K.Adj x y) : K.degree y ≤ 3 := by
    have related : H.Adj a y ∨ H.Adj b y := by
      rcases exceptional x hx with ex | ex
      · exact Or.inl (by simpa only [← ex] using sub edge)
      · exact Or.inr (by simpa only [← ex] using sub edge)
    exact (SimpleGraph.degree_le_of_le (v := y) sub).trans (nearH y related).le
  have high (x y : X) (highX : 4 ≤ K.degree x) (highY : 4 ≤ K.degree y) (edge : K.Adj x y) : False :=
    independent x y edge (by simpa only [count_degree] using highX) (by simpa only [count_degree] using highY)
  have exactA : K.degree a = 2 := Nat.le_antisymm
    ((SimpleGraph.degree_le_of_le (v := a) sub).trans atA.le) (floorK a)
  have exactB : K.degree b = 2 := Nat.le_antisymm
    ((SimpleGraph.degree_le_of_le (v := b) sub).trans atB.le) (floorK b)
  exact ⟨X,inferInstance,K,inferInstance,a,b,IsContained.of_le sub,distinct,exactA,exactB,
    floorK,exceptional,separated,near,high⟩

end W9061608.StructuralCore
