import PrunedEndpoints

/-! Compute the closure mask for graph paths of lengths three, seven, and fifteen. -/

namespace W402.EndpointMasks

/-- Each entry extends the preceding frontier backwards by one edge. -/
def backwardLayers (n : Nat) (rows : Nat → Nat) (targets avoid depth : Nat) : List Nat :=
  (List.range depth).scanl (fun frontier _ => without (expand n rows frontier) avoid) targets

private def cachedSearch (n : Nat) (rows : Nat → Nat) (pivot targets depth : Nat) : Nat :=
  let layers := backwardLayers n rows targets (2^pivot) (depth+1)
  pruned n rows (fun left _ => layers[left]?.getD 0) targets depth pivot (2^pivot)

/-- The masks supplied for the two longer lengths can restrict the search to
potential closing edges surviving a graph decomposition. -/
def hybrid (n : Nat) (rows : Nat → Nat) (start targets seven sixteen : Nat) : Nat :=
  let three := expand n rows (expand n rows (rows start)) &&& targets
  let next := without (targets &&& seven) three
  let middle := if next = 0 then 0 else cachedSearch n rows start next 5
  let rest := without (targets &&& sixteen) (three ||| middle)
  let last := if rest = 0 then 0 else cachedSearch n rows start rest 13
  three ||| middle ||| last

private theorem guarded_cached_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (sound : ∀ u v, v < n → (rows u).testBit v = true → v ∈ neighbors u)
    (loopless : ∀ v, v ∉ neighbors v) {start selection depth last : Nat} (inside : last < n)
    (hit : (if selection = 0 then 0 else cachedSearch n rows start selection depth).testBit last = true) :
    (endpoints neighbors (depth+2) start (2^start)).testBit last = true := by
  by_cases empty : selection = 0
  · simp [empty] at hit
  · rw [if_neg empty] at hit
    exact pruned_sound n rows neighbors _ selection sound loopless depth start _ last inside hit

theorem hybrid_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat)
    (sound : ∀ u v, v < n → (rows u).testBit v = true → v ∈ neighbors u)
    (loopless : ∀ v, v ∉ neighbors v) {start targets seven sixteen last : Nat}
    (inside : last < n) (different : start ≠ last) (nonedge : last ∉ neighbors start)
    (hit : (hybrid n rows start targets seven sixteen).testBit last = true) :
    (endpoints neighbors 3 start (2^start)).testBit last = true ∨
    (endpoints neighbors 7 start (2^start)).testBit last = true ∨
    (endpoints neighbors 15 start (2^start)).testBit last = true := by
  unfold hybrid at hit
  simp only [Nat.testBit_or, Bool.or_eq_true_iff] at hit
  rcases hit with (short | middle) | long
  · rw [Nat.testBit_and] at short
    exact Or.inl (three_steps_sound n rows neighbors start last sound loopless inside different nonedge
      (Bool.and_eq_true_iff.mp short).1)
  · exact Or.inr (Or.inl (guarded_cached_sound n rows neighbors sound loopless (depth:=5) inside middle))
  · exact Or.inr (Or.inr (guarded_cached_sound n rows neighbors sound loopless (depth:=13) inside long))

end W402.EndpointMasks

#print axioms W402.EndpointMasks.hybrid_sound
