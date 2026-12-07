import GuardedBundles
import BoardRings

/-! Concrete cycle witnesses exclude individual edges during a complete canonical neighbor batch. -/
namespace W402.GrowthProgram

open SimpleGraph NeighborBundles W402.EndpointCapacity

abbrev WitnessGuide := Nat → Nat → List Nat

def witnessAllows (board : Board) (pivot target : Nat) (witness : List Nat) : Bool :=
  !(ringCheck (addEdge board pivot target) witness)

def witnessLabels (guide : WitnessGuide) (minimal : Bool) (board : Board) (pivot : Nat) : List Nat :=
  (initialLabels minimal board pivot).filter fun target =>
    witnessAllows board pivot target (guide 0 target)

def witnessGuard (guide : WitnessGuide) : Board → Nat → Nat → List Nat → Bool
  | _, _, _, [] => true
  | board, pivot, phase, target :: rest =>
      (decide (phase = 0) || witnessAllows board pivot target (guide phase target)) &&
        witnessGuard guide (addEdge board pivot target) pivot (target+1) rest

def witnessChildren (guide : WitnessGuide) (minimal : Bool) (board : Board) (pivot : Nat) : List Board :=
  let groups := RowClasses.groups board (witnessLabels guide minimal board pivot)
  let choices := bundles groups (21-board.size) (required pivot-count (adjacent board pivot) board.size)
  (choices.filter fun pair => witnessGuard guide board pivot 0 pair.1).map fun pair =>
    addFresh (addNamed board pivot pair.1) pivot pair.2

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}

theorem Placement.witness_kept {board : Board} (placement : Placement G.Adj a b board)
    (free : ∀ exponent : Nat, 2 ≤ exponent → ¬ cycleGraph (2^exponent) ⊑ G)
    {pivot target : Nat} (inside : pivot < board.size) (named : target < board.size)
    (witness : List Nat) (edge : G.Adj (placement.name pivot) (placement.name target)) :
    witnessAllows board pivot target witness = true := by
  cases result : ringCheck (addEdge board pivot target) witness with
  | false => simp [witnessAllows, result]
  | true =>
    let extended := placement.named (fun _ _ present => present.symm) inside named edge
    obtain ⟨exponent, lower, cycle⟩ := extended.ringCheck_sound witness result
    exact (free exponent lower cycle).elim

theorem Placement.witness_bundles {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (guide : WitnessGuide) (symmetric : Symmetric board) (pivot : Nat) (inside : pivot < board.size)
    (ordinary : ∀ target, target < board.size → adjacent board pivot target = false →
      G.Adj (placement.name pivot) (placement.name target) → 2 ≤ target) :
    ∃ pair ∈ bundles (RowClasses.groups board (witnessLabels guide minimal board pivot))
        (21-board.size) (required pivot-count (adjacent board pivot) board.size),
      Nonempty (Placement G.Adj a b (addFresh (addNamed board pivot pair.1) pivot pair.2)) := by
  let labels := witnessLabels guide minimal board pivot
  let groups := RowClasses.groups board labels
  have initial {target : Nat} (member : target ∈ groups.flatten) :
      target ∈ initialLabels minimal board pivot := by
    have selected := (RowClasses.groups_perm board labels).mem_iff.mp member
    exact (List.mem_filter.mp selected).1
  have partition : groups.flatten.Nodup := RowClasses.groups_nodup board labels
    (((List.nodup_range board.size).filter _).filter _)
  apply placement.batch_children_cover groups pivot (required pivot) partition inside
    (placement.required_degree world inside) world.cap symmetric
  · intro group member target selected
    have shape := mem_initialLabels.mp (initial (List.mem_flatten.mpr ⟨group, member, selected⟩))
    exact ⟨shape.1, shape.2.1⟩
  · exact RowClasses.groups_rows board labels
  · intro group member chosen
    exact (mem_initialLabels.mp (initial (List.mem_flatten.mpr ⟨group, member, chosen⟩))).2.2.1 rfl
  · intro target named unknown edge
    apply (RowClasses.groups_perm board labels).mem_iff.mpr
    have candidate : target ∈ initialLabels minimal board pivot := by
      apply mem_initialLabels.mpr
      refine ⟨named, ordinary target named unknown edge, ?_, unknown,
        placement.unsaturated_unknown world symmetric inside named unknown edge⟩
      intro same
      subst target
      exact edge.ne rfl
    apply List.mem_filter.mpr
    exact ⟨candidate, placement.witness_kept world.free inside named (guide 0 target) edge⟩

theorem witnessGuard_of_real (guide : WitnessGuide) {minimal : Bool} (world : World G a b minimal)
    {board : Board} (bounded : Bounded board) (large : 2 ≤ board.size)
    (pivot : Nat) (inside : pivot < board.size) (old : List Nat)
    (oldInside : ∀ target ∈ old, target < board.size) (fresh : Nat)
    (room : board.size + fresh ≤ 21)
    (placement : Placement G.Adj a b (addFresh (addNamed board pivot old) pivot fresh))
    (phase : Nat) : witnessGuard guide board pivot phase old = true := by
  induction old generalizing board phase with
  | nil => rfl
  | cons target rest ih =>
    have targetInside := oldInside target List.mem_cons_self
    have pivotBound : pivot < 22 := by omega
    have targetBound : target < 22 := by omega
    have same : (addEdge board pivot target).size = board.size := by
      change max board.size (target + 1) = board.size
      omega
    have remainingInside : ∀ vertex ∈ rest, vertex < (addEdge board pivot target).size := by
      intro vertex member
      rw [same]
      exact oldInside vertex (List.mem_cons_of_mem target member)
    have remainingBounds : ∀ vertex ∈ rest, vertex < 22 := by
      intro vertex member
      have bound := oldInside vertex (List.mem_cons_of_mem target member)
      omega
    have namedSize := addNamed_size (addEdge board pivot target) pivot rest remainingInside
    have finalRoom : (addNamed (addEdge board pivot target) pivot rest).size + fresh ≤ 21 := by
      rw [namedSize, same]
      exact room
    have tailExtension : Extends (addEdge board pivot target)
        (addFresh (addNamed (addEdge board pivot target) pivot rest) pivot fresh) :=
      (addNamed_extends _ pivot rest pivotBound remainingBounds).trans
        (addFresh_extends _ pivot fresh pivotBound finalRoom)
    let before := placement.restrict bounded large
      ((addEdge_extends board pivotBound targetBound).trans tailExtension)
    have inserted : adjacent (addEdge board pivot target) pivot target = true :=
      (adjacent_add board pivotBound targetBound targetBound).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have edge := (placement.holds pivot target pivotBound targetBound
      (tailExtension.2 pivot target pivotBound targetBound inserted)).2.2
    have kept := before.witness_kept world.free inside targetInside (guide phase target) edge
    have tail : witnessGuard guide (addEdge board pivot target) pivot (target+1) rest = true :=
      ih (board := addEdge board pivot target) (phase := target+1)
        (addEdge_bounded bounded inside pivotBound targetBound)
        (by rw [same]; exact large) (by rw [same]; exact inside) remainingInside
        (by rw [same]; exact room) placement
    exact Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr (Or.inr kept), tail⟩

theorem Placement.witness_children {board : Board} {minimal : Bool}
    (placement : Placement G.Adj a b board) (world : World G a b minimal)
    (apart : ¬ G.Adj a b) (guide : WitnessGuide) (symmetric : Symmetric board)
    (pivot : Nat) (inside : pivot < board.size)
    (ready : pivot < 2 ∨ marksReady board = true) :
    ∃ child ∈ witnessChildren guide minimal board pivot, Nonempty (Placement G.Adj a b child) := by
  have ordinary (target : Nat) (named : target < board.size)
      (unknown : adjacent board pivot target = false)
      (edge : G.Adj (placement.name pivot) (placement.name target)) : 2 ≤ target := by
    rcases ready with marked | full
    · exact placement.ordinary_neighbor_of_marked apart marked edge
    · exact placement.unknown_ordinary world symmetric (marksReady_all full) inside named unknown edge
  obtain ⟨pair, member, actual⟩ := placement.witness_bundles world guide symmetric pivot inside ordinary
  obtain ⟨childPlacement⟩ := actual
  obtain ⟨capacity, labels⟩ := bundles_members
    (RowClasses.groups board (witnessLabels guide minimal board pivot)) (21-board.size)
    (required pivot-count (adjacent board pivot) board.size) pair.1 pair.2 member
  have oldInside : ∀ target ∈ pair.1, target < board.size := by
    intro target selected
    have grouped := labels target selected
    have pruned := (RowClasses.groups_perm board (witnessLabels guide minimal board pivot)).mem_iff.mp grouped
    exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1
  have small := placement.small
  have checked := witnessGuard_of_real guide world placement.bounded placement.large
    pivot inside pair.1 oldInside pair.2 (by omega) childPlacement 0
  refine ⟨_, ?_, ⟨childPlacement⟩⟩
  apply List.mem_map.mpr
  exact ⟨pair, List.mem_filter.mpr ⟨member, checked⟩, rfl⟩

theorem witnessChildren_preserve (guide : WitnessGuide) {board : Board} {minimal : Bool} {pivot : Nat}
    (symmetric : Symmetric board) (small : board.size ≤ 21) (inside : pivot < board.size)
    {child : Board} (member : child ∈ witnessChildren guide minimal board pivot) :
    child.size ≤ 21 ∧ Symmetric child ∧ Extends board child := by
  obtain ⟨pair, filtered, rfl⟩ := List.mem_map.mp member
  have chosen := (List.mem_filter.mp filtered).1
  apply bundles_preserve board (RowClasses.groups board (witnessLabels guide minimal board pivot))
    pivot (required pivot-count (adjacent board pivot) board.size) symmetric small inside _ pair chosen
  intro target grouped
  have pruned := (RowClasses.groups_perm board (witnessLabels guide minimal board pivot)).mem_iff.mp grouped
  exact (mem_initialLabels.mp (List.mem_filter.mp pruned).1).1

end W402.GrowthProgram

#print axioms W402.GrowthProgram.Placement.witness_kept
#print axioms W402.GrowthProgram.Placement.witness_bundles
#print axioms W402.GrowthProgram.witnessGuard_of_real
#print axioms W402.GrowthProgram.Placement.witness_children
#print axioms W402.GrowthProgram.witnessChildren_preserve
