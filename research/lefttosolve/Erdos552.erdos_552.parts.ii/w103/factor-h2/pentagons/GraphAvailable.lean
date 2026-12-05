import SaturationBand
import GraphCut
import GraphIncidence
import GraphTutte
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Individually available edges in the ordinary Mathlib graph on the original vertex type. -/
namespace Ramsey552.GraphAvailable
open SimpleGraph Ramsey552.GadgetCardinality

variable {V : Type}

def model (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G) : EdgePentagons.Graph V where
  adj := G.Adj
  symm := fun h => h.symm
  loopless := fun x => G.loopless.irrefl x
  unique := fun ne a b c d => GraphCut.common_neighbor_unique G free ne a b c d

private theorem free_of_unique (G : SimpleGraph V) (uniq : AddEdge.Unique G.Adj) :
    ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨copy⟩
  have distinct : copy 0 ≠ copy 2 := fun eq => (by decide : (0:Fin 4) ≠ 2) (copy.injective eq)
  have eq : copy 1=copy 3 := uniq distinct
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide))
    (copy.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))
  exact (by decide : (1:Fin 4) ≠ 3) (copy.injective eq)

private theorem add_edges (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    {u w : V} (different : u≠w) (p q : V) :
    (G ⊔ edge u w).Adj p q ↔ AddEdge.addAdj (model G free) u w p q := by
  rw [SimpleGraph.sup_adj,SimpleGraph.edge_adj]
  change (G.Adj p q ∨ (AddEdge.Pair u w p q ∧ p≠q)) ↔ (G.Adj p q ∨ AddEdge.Pair u w p q)
  constructor
  · rintro (h|⟨h,_⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact Or.inl h
    · refine Or.inr ⟨h,?_⟩
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact different
      · exact Ne.symm different

/-- The existential extension by a single edge is exactly Mathlib's edge supremum. -/
theorem extend_iff (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    {u w : V} (different : u≠w) : AddEdge.ExtendEdge (model G free) u w ↔
      ¬ (cycleGraph 4).IsContained (G ⊔ edge u w) := by
  let H := G ⊔ edge u w
  have rel := add_edges G free different
  constructor
  · rintro ⟨F,hF⟩
    apply free_of_unique H
    intro p q a b pq pa qa pb qb
    exact F.unique pq ((hF _ _).mpr ((rel _ _).mp pa)) ((hF _ _).mpr ((rel _ _).mp qa))
      ((hF _ _).mpr ((rel _ _).mp pb)) ((hF _ _).mpr ((rel _ _).mp qb))
  · intro ok
    exact ⟨model H ok,rel⟩

/-- A nonedge produces a four-cycle exactly when its endpoints already had a three-edge walk. -/
theorem edge_free_iff_no_three (G : SimpleGraph V) (free : ¬ (cycleGraph 4).IsContained G)
    {u w : V} (different : u≠w) (nonedge : ¬G.Adj u w) :
    (¬ (cycleGraph 4).IsContained (G ⊔ edge u w)) ↔
      ¬ ∃ a b,G.Adj u a ∧ G.Adj a b ∧ G.Adj b w :=
  (extend_iff G free different).symm.trans (AddEdge.extend_iff_no_three (model G free) different nonedge)

/-- At most `2*c+7` of the missing edges at a given vertex can individually
be added without creating a copy of C₄. -/
theorem available_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (k c : Nat) (regular : ∀ x,G.degree x=k)
    (u : V) (band : Fintype.card V < (k+c+3)^2)
    (large : (c+3)*(c+3)+(2*c+8)*(2*c+8)<k) :
    Nat.card {w : V // w≠u ∧ ¬G.Adj u w ∧ ¬(cycleGraph 4).IsContained (G ⊔ edge u w)} ≤ 2*c+7 := by
  classical
  let xs := GraphTutte.enumeration V
  let M := model G free
  have reg (v : V) : num xs.elems (M.adj v)=k := (GraphIncidence.count_neighbors G xs v).trans (regular v)
  have size : xs.elems.length < (k+c+3)^2 := (GraphIncidence.enumeration_card xs).trans_lt band
  have out := SaturationBand.available_degree M xs k c reg u size large
  let P := fun w : V => w≠u ∧ ¬G.Adj u w ∧ ¬(cycleGraph 4).IsContained (G ⊔ edge u w)
  let Q := fun w : V => w≠u ∧ ¬M.adj u w ∧ AddEdge.ExtendEdge M u w
  have same (w : V) : P w ↔ Q w := by
    constructor
    · rintro ⟨diff,no,legal⟩
      exact ⟨diff,no,(extend_iff G free (Ne.symm diff)).mpr legal⟩
    · rintro ⟨diff,no,legal⟩
      exact ⟨diff,no,(extend_iff G free (Ne.symm diff)).mp legal⟩
  calc
    Nat.card {w : V // P w} = num xs.elems P := (GraphIncidence.count_subtype xs P).symm
    _ = num xs.elems Q := numCongr _ _ _ same
    _ ≤ _ := out

#print axioms extend_iff
#print axioms edge_free_iff_no_three
#print axioms available_degree
end Ramsey552.GraphAvailable
