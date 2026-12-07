import PhysicalBundle
import RowClasses
import BundleInvariant

/-! The genuine graph supplies a realizable canonical neighbor batch once both
marked vertices have their two known neighbors. -/
namespace W402.GrowthProgram
open SimpleGraph NeighborBundles W402.EndpointCapacity

def branchLabels (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (List.range board.size).filter fun j =>
    decide (2 ≤ j ∧ j ≠ pivot) && !adjacent board pivot j && allowed minimal board pivot j

theorem mem_branchLabels {minimal : Bool} {board : Board} {pivot j : Nat} :
    j ∈ branchLabels minimal board pivot ↔
      j < board.size ∧ 2 ≤ j ∧ j ≠ pivot ∧ adjacent board pivot j = false ∧
        allowed minimal board pivot j = true := by
  simp [branchLabels,Bool.and_eq_true_iff,and_assoc]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.allowed_neighbor {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    {pivot j : Nat} (inside : pivot < board.size) (named : j < board.size)
    (edge : G.Adj (p.name pivot) (p.name j)) : allowed minimal board pivot j = true := by
  let names : Fin board.size ↪ V :=
    ⟨fun i => p.name i.val,fun i j same => Fin.ext (p.injective _ _ i.isLt j.isLt same)⟩
  have small := p.small
  apply all_neighbors_allowed G names (matrixRow board) _
    (⟨pivot,inside⟩ : Fin board.size) _ _ world.free (⟨j,named⟩ : Fin board.size) edge
  · intro u v bit
    have positive : adjacent board u.val v.val = true := by
      simpa only [matrixRow,adjacent,Nat.testBit_shiftRight] using bit
    exact (p.holds u.val v.val (by omega) (by omega) positive).2.2
  · intro y saturated z adjacent
    exact saturation_covers world p y saturated z adjacent

theorem Placement.unknown_ordinary {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board)
    (fullMarks : ∀ j, j < 2 → 2 ≤ count (adjacent board j) board.size)
    {pivot j : Nat} (inside : pivot < board.size) (named : j < board.size)
    (unknown : adjacent board pivot j = false)
    (edge : G.Adj (p.name pivot) (p.name j)) : 2 ≤ j := by
  by_contra low
  have marked : j < 2 := by omega
  have counts : visibleDegree board.size (matrixRow board) j =
      count (adjacent board j) board.size := by
    change flagCount (fun i => (matrixRow board j).testBit i) board.size = _
    have flags : (fun i => (matrixRow board j).testBit i) = adjacent board j := by
      funext i
      exact Nat.testBit_shiftRight _
    rw [flags]
    exact (flagCount_eq_card _ _).trans (count_named_flags _ _).symm
  have saturated : saturatedAt board.size (matrixRow board) minimal j = true := by
    apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true marked,decide_eq_true ?_⟩
    rw [counts]
    exact fullMarks j marked
  have known := saturation_covers world p ⟨j,named⟩ saturated ⟨pivot,inside⟩ edge.symm
  have positive : adjacent board j pivot = true := by
    simpa only [matrixRow,adjacent,Nat.testBit_shiftRight] using known
  have small := p.small
  have opposite := symmetric j pivot (by omega) (by omega) positive
  rw [unknown] at opposite
  cases opposite

theorem Placement.required_degree {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    {pivot : Nat} (inside : pivot < board.size) : required pivot ≤ G.degree (p.name pivot) := by
  by_cases marked : pivot < 2
  · simpa only [required,if_pos marked] using world.floor (p.name pivot)
  · rw [required,if_neg marked]
    have large := p.large
    apply world.ordinary
    · intro equal
      have same := p.injective pivot 0 inside (by omega) (equal.trans p.first.symm)
      omega
    · intro equal
      have same := p.injective pivot 1 inside (by omega) (equal.trans p.second.symm)
      omega

theorem Placement.world_bundles {board : Board} {minimal : Bool}
    (p : Placement G.Adj a b board) (world : World G a b minimal)
    (symmetric : Symmetric board)
    (fullMarks : ∀ j, j < 2 → 2 ≤ count (adjacent board j) board.size)
    (pivot : Nat) (inside : pivot < board.size) :
    ∃ pair ∈ bundles (RowClasses.groups board (branchLabels minimal board pivot))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := branchLabels minimal board pivot
  let groups := RowClasses.groups board labels
  have labelShape {j : Nat} (member : j ∈ groups.flatten) :
      j < board.size ∧ 2 ≤ j ∧ j ≠ pivot ∧ adjacent board pivot j = false ∧
        allowed minimal board pivot j = true :=
    mem_branchLabels.mp ((RowClasses.groups_perm board labels).mem_iff.mp member)
  have partition : groups.flatten.Nodup := RowClasses.groups_nodup board labels
    ((List.nodup_range board.size).filter _)
  apply p.batch_children_cover groups pivot (required pivot) partition inside
    (p.required_degree world inside) world.cap symmetric
  · intro group member i selected
    have shape := labelShape (List.mem_flatten.mpr ⟨group,member,selected⟩)
    exact ⟨shape.1,shape.2.1⟩
  · exact RowClasses.groups_rows board labels
  · intro group member chosen
    exact (labelShape (List.mem_flatten.mpr ⟨group,member,chosen⟩)).2.2.1 rfl
  · intro j named unknown edge
    apply (RowClasses.groups_perm board labels).mem_iff.mpr
    apply mem_branchLabels.mpr
    refine ⟨named,p.unknown_ordinary world symmetric fullMarks inside named unknown edge,?_,
      unknown,p.allowed_neighbor world inside named edge⟩
    intro same
    subst j
    exact edge.ne rfl

end W402.GrowthProgram
#print axioms W402.GrowthProgram.Placement.allowed_neighbor
#print axioms W402.GrowthProgram.Placement.unknown_ordinary
#print axioms W402.GrowthProgram.Placement.required_degree
#print axioms W402.GrowthProgram.Placement.world_bundles
