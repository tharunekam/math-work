import ThreeSteps

/-! Backtracking can prune arbitrary branches and finish the last two edges by a bitset expansion.
Each reported endpoint still represents a simple path of the required length. -/

namespace W402.EndpointMasks

def without (mask used : Nat) : Nat := mask ^^^ (mask &&& used)

theorem without_iff (mask used bit : Nat) : (without mask used).testBit bit = true ↔
    mask.testBit bit = true ∧ used.testBit bit = false := by
  simp only [without, Nat.testBit_xor, Nat.testBit_and]
  cases mask.testBit bit <;> cases used.testBit bit <;> decide

/-- A positive result uses a fresh intermediate vertex and a distinct, fresh last vertex. -/
def lastTwo (n : Nat) (rows : Nat → Nat) (atVertex used targets layer : Nat) : Nat :=
  expand n rows (without (rows atVertex &&& layer) used) &&& without targets used

theorem lastTwo_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (sound : ∀ a b, b < n → (rows a).testBit b = true → b ∈ neighbors a)
    (loopless : ∀ a, a ∉ neighbors a) {atVertex used targets layer last : Nat}
    (inside : last < n) (hit : (lastTwo n rows atVertex used targets layer).testBit last = true) :
    (endpoints neighbors 2 atVertex used).testBit last = true := by
  obtain ⟨walk, endFresh⟩ := Bool.and_eq_true_iff.mp (by
    simpa only [lastTwo, Nat.testBit_and] using hit)
  obtain ⟨middle, bounded, fromHead, toLast⟩ := (expand_iff _ _ _ _).mp walk
  obtain ⟨edgeAndLayer, midUnused⟩ := (without_iff _ _ _).mp fromHead
  have edgeBit := (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..).symm ▸ edgeAndLayer)).1
  have first := sound _ _ bounded edgeBit
  have second := sound _ _ inside toLast
  have lastUnused := ((without_iff _ _ _).mp endFresh).2
  have different : middle ≠ last := by
    intro equal
    subst last
    exact loopless _ second
  apply (endpoints_iff _ _ _ _ _).mpr
  refine ⟨[middle,last], rfl, ?_, ?_, .step first (.step second (.stop _))⟩
  · simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] using different
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact midUnused
    · exact lastUnused

/-- The arbitrary layer mask can use any preliminary reachability or component calculation. -/
def pruned (n : Nat) (rows : Nat → Nat) (layer : Nat → Nat → Nat) (targets : Nat) :
    Nat → Nat → Nat → Nat
  | 0, x, used => lastTwo n rows x used targets (layer 1 x)
  | k+1, x, used =>
    unionMasks (((List.range n).filter (fun y =>
      (without (rows x &&& layer (k+2) x) used).testBit y)).map fun y =>
        pruned n rows layer targets k y (used ||| 2^y))

theorem pruned_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (layer : Nat → Nat → Nat) (targets : Nat)
    (sound : ∀ a b, b < n → (rows a).testBit b = true → b ∈ neighbors a)
    (loopless : ∀ a, a ∉ neighbors a) (k x used last : Nat) (inside : last < n)
    (hit : (pruned n rows layer targets k x used).testBit last = true) :
    (endpoints neighbors (k+2) x used).testBit last = true := by
  induction k generalizing x used with
  | zero => exact lastTwo_sound _ _ _ sound loopless inside hit
  | succ k ih =>
    change (unionMasks _).testBit last = true at hit
    obtain ⟨mask, selected, ends⟩ := (member_unionMasks _ _).mp hit
    obtain ⟨y, eligible, rfl⟩ := List.mem_map.mp selected
    obtain ⟨bounded, first⟩ := List.mem_filter.mp eligible
    obtain ⟨pair, fresh⟩ := (without_iff _ _ _).mp first
    rw [Nat.testBit_and] at pair
    have edge := sound x y (List.mem_range.mp bounded) (Bool.and_eq_true_iff.mp pair).1
    change (unionMasks _).testBit last = true
    refine (member_unionMasks _ _).mpr ⟨_, List.mem_map.mpr ⟨y,edge,rfl⟩, ?_⟩
    simpa only [fresh, Bool.false_eq_true, if_false] using ih y (used ||| 2^y) ends

end W402.EndpointMasks

#print axioms W402.EndpointMasks.without_iff
#print axioms W402.EndpointMasks.lastTwo_sound
#print axioms W402.EndpointMasks.pruned_sound
