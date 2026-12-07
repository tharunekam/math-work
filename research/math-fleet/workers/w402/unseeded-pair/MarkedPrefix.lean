import MarkedTwins
import TwinPrefix

namespace W402.GrowthProgram

open W402.RankedAdvice (Shuffles transpose prefix_covers)

/-- A sequence of equal-row transpositions transports a marked placement of
the entire board and preserves the original image under the composed renaming. -/
theorem Placement.of_shuffles {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} {group : List Nat} {rename : Nat → Nat}
    (p : Placement edge a b board) (shuffle : Shuffles group rename)
    (valid : ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 → adjacent board i z = adjacent board j z) :
    ∃ q : Placement edge a b board, ∀ i, q.name i = p.name (rename i) := by
  induction shuffle generalizing p with
  | identity => exact ⟨p, fun _ => rfl⟩
  | @swap r s prior hr hs _ ih =>
    let changed := p.swapTwins (valid r hr).1 (valid s hs).1
      (valid r hr).2 (valid s hs).2 symmetric (rows r hr s hs)
    obtain ⟨q, agrees⟩ := ih changed
    exact ⟨q, fun i => agrees i⟩

/-- Any realized choice of old neighbors from one twin class is realized by its
prefix of the same length. The pivot and all labels outside the class keep their image. -/
theorem Placement.realize_prefix {V : Type u} {edge : V → V → Prop} {a b : V}
    {board : Board} (p : Placement edge a b board) (group targets : List Nat)
    (distinct : group.Nodup) (unique : targets.Nodup) (subset : ∀ i ∈ targets, i ∈ group)
    (valid : ∀ i ∈ group, i < board.size ∧ 2 ≤ i)
    (symmetric : ∀ i j, i < 22 → j < 22 → adjacent board i j = true → adjacent board j i = true)
    (rows : ∀ i ∈ group, ∀ j ∈ group, ∀ z, z < 22 → adjacent board i z = adjacent board j z)
    (pivot : Nat) (away : pivot ∉ group) (chosen : ∀ j ∈ targets, edge (p.name pivot) (p.name j)) :
    ∃ q : Placement edge a b board, (∀ i, i ∉ group → q.name i = p.name i) ∧
      ∀ j ∈ group.take targets.length, edge (q.name pivot) (q.name j) := by
  obtain ⟨rename, shuffle, mapped⟩ := prefix_covers group targets distinct unique subset
  obtain ⟨q, agrees⟩ := p.of_shuffles shuffle valid symmetric rows
  have fixed (i : Nat) (hi : i ∉ group) : q.name i = p.name i :=
    (agrees i).trans (congrArg p.name (shuffle.fixed i hi))
  refine ⟨q, fixed, ?_⟩
  intro j member
  rw [fixed pivot away, agrees j]
  apply chosen
  rw [← mapped]
  exact List.mem_map_of_mem member

end W402.GrowthProgram

#print axioms W402.GrowthProgram.Placement.of_shuffles
#print axioms W402.GrowthProgram.Placement.realize_prefix
