module
public import ProfileOrbit
public section
namespace Erdos132.Coverage.ProjectionCell
open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.ProfileRules
open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded

structure Cell where
  k : Nat
  pair : Bool
  base : Nat
  first : Nat
  second : Nat
  shade : Fin 4
  word : Nat

@[expose] def extra (c : Cell) : Nat := if c.pair then 2 else 1
@[expose] def size (c : Cell) : Nat := c.k+extra c

theorem positive (c : Cell) : 0<size c := by
  unfold size extra
  split <;> omega

/-- The finite local graph corresponding to the mask key and set bit. -/
@[expose] def graph (c : Cell) : Graph (size c) := fun i j =>
  let a := min i.val j.val
  let b := max i.val j.val
  if b<c.k then digit c.base (edgePos c.k a b)
  else if a<c.k then digit (if b=c.k then c.first else c.second) a
  else c.shade

theorem symmetric (c : Cell) (i j : Fin (size c)) : graph c i j = graph c j i := by
  simp only [graph,Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]

@[expose] def Valid (c : Cell) : Prop :=
  let id := modelId c.word
  let f : Fin (sites id) → Fin (size c) := site (positive c) c.word
  (∀ i j, f i=f j → i=j) ∧ (∀ a b, colour c.word a=colour c.word b → a=b) ∧
  ∀ i j, i≠j → graph c (f i) (f j) = colour c.word (model (sites id) (codes id) i j)

instance (c : Cell) : Decidable (Valid c) := by
  unfold Valid
  infer_instance

@[expose] def check (c : Cell) : Bool :=
  excluded (modelId c.word) && (sites (modelId c.word) == size c) && decide (Valid c)

theorem sound (c : Cell) (h : check c = true) :
    excluded (modelId c.word) = true ∧
      Embeds (model (sites (modelId c.word)) (codes (modelId c.word))) (graph c) := by
  obtain ⟨allowed,geometric⟩ := Bool.and_eq_true_iff.mp h
  have hg := of_decide_eq_true geometric
  exact ⟨(Bool.and_eq_true_iff.mp allowed).1, site (positive c) c.word,colour c.word,
    hg.1,hg.2.1,hg.2.2⟩

theorem transfer (cells : List Cell) (h : cells.all check = true) (c : Cell) (hc : c ∈ cells)
    {n : Nat} (G : Graph n) (placement : Embeds (graph c) G) :
    ∃ j : Id, excluded j = true ∧ Embeds (model (sites j) (codes j)) G := by
  have hv := sound c ((List.all_eq_true.mp h) c hc)
  exact ⟨modelId c.word,hv.1,compose hv.2 placement⟩

end Erdos132.Coverage.ProjectionCell
#print axioms Erdos132.Coverage.ProjectionCell.sound
#print axioms Erdos132.Coverage.ProjectionCell.transfer
