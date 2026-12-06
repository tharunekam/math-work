import EndpointMasks

/-! Two Boolean neighborhood expansions give the endpoints of three-step paths to a nonneighbor. -/

namespace W402.EndpointMasks

def expand (n : Nat) (rows : Nat → Nat) (frontier : Nat) : Nat :=
  unionMasks (((List.range n).filter (fun u => frontier.testBit u)).map rows)

theorem expand_iff (n : Nat) (rows : Nat → Nat) (frontier v : Nat) :
    (expand n rows frontier).testBit v = true ↔
      ∃ u, u < n ∧ frontier.testBit u = true ∧ (rows u).testBit v = true := by
  rw [expand, member_unionMasks]
  constructor
  · rintro ⟨mask, member, hit⟩
    obtain ⟨u, both, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, first⟩ := List.mem_filter.mp both
    exact ⟨u, List.mem_range.mp inside, first, hit⟩
  · rintro ⟨u, inside, selected, hit⟩
    exact ⟨rows u, List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr inside, selected⟩, rfl⟩, hit⟩

/-- The only repeated-vertex three-edge walks between distinct endpoints use their direct edge. -/
theorem path_three_of_steps (neighbors : Nat → List Nat) (x y : Nat)
    (loopless : ∀ u, u ∉ neighbors u) (different : x ≠ y) (nonedge : y ∉ neighbors x)
    {a b : Nat} (first : a ∈ neighbors x) (middle : b ∈ neighbors a) (last : y ∈ neighbors b) :
    (endpoints neighbors 3 x (2^x)).testBit y = true := by
  have xa : x ≠ a := by
    intro same
    cases same
    exact loopless _ first
  have xb : x ≠ b := by
    intro same
    cases same
    exact nonedge last
  have ab : a ≠ b := by
    intro same
    cases same
    exact loopless _ middle
  have ay : a ≠ y := by
    intro same
    cases same
    exact nonedge first
  have byv : b ≠ y := by
    intro same
    cases same
    exact loopless _ last
  refine (endpoints_iff _ _ _ _ _).mpr ⟨[a,b,y], rfl, ?_, ?_, .step first (.step middle (.step last (.stop _)))⟩
  · simp [ab, ay, byv]
  · intro v member
    rw [Nat.testBit_two_pow]
    apply decide_eq_false
    intro same
    have excluded : x ∉ [a,b,y] := by simp [xa, xb, different]
    exact excluded (same.symm ▸ member)

theorem three_steps_sound (n : Nat) (rows : Nat → Nat) (neighbors : Nat → List Nat) (x y : Nat)
    (known : ∀ u v, v < n → (rows u).testBit v = true → v ∈ neighbors u)
    (loopless : ∀ u, u ∉ neighbors u) (inside : y < n) (different : x ≠ y)
    (nonedge : y ∉ neighbors x)
    (hit : (expand n rows (expand n rows (rows x))).testBit y = true) :
    (endpoints neighbors 3 x (2^x)).testBit y = true := by
  obtain ⟨b, hb, between, last⟩ := (expand_iff _ _ _ _).mp hit
  obtain ⟨a, ha, first, middle⟩ := (expand_iff _ _ _ _).mp between
  exact path_three_of_steps neighbors x y loopless different nonedge (known x a ha first)
    (known a b hb middle) (known b y inside last)

end W402.EndpointMasks

#print axioms W402.EndpointMasks.expand_iff
#print axioms W402.EndpointMasks.path_three_of_steps
#print axioms W402.EndpointMasks.three_steps_sound
