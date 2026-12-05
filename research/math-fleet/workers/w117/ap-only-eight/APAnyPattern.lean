import APWindow

/-! Transport any 256-cell AP-only red exclusion to both orientations of a 278-cell interval. -/

namespace GreenAPWindow

def PatternExcluded (cells : List Nat) : Prop :=
  ∀ g : Nat → Bool, GreenAP256.NoTriple g → GreenAP256.HasEdges g →
    ¬ ∀ x ∈ cells, g x = true

theorem forward_pattern {cells : List Nat} (inside : ∀ x ∈ cells, x < 256)
    (excluded : PatternExcluded cells) {f : Nat → Bool} {b : Nat} (hb : b ≤ 22)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ cells.map (fun x => b+x), f y = true := by
  intro h
  apply excluded (forward f b) (forward_red hb hr) (forward_blue hb hp)
  intro x hx
  have red := h (b+x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simpa only [forward, if_pos (inside x hx)] using red

theorem backward_pattern {cells : List Nat} (inside : ∀ x ∈ cells, x < 256)
    (excluded : PatternExcluded cells) {f : Nat → Bool} {b : Nat} (hb : b ≤ 22)
    (hr : RedFree 278 f) (hp : BlueFree 278 f) :
    ¬ ∀ y ∈ cells.map (fun x => b+(255-x)), f y = true := by
  intro h
  apply excluded (backward f b) (backward_red hb hr) (backward_blue hb hp)
  intro x hx
  have red := h (b+(255-x)) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  simpa only [backward, if_pos (inside x hx)] using red

end GreenAPWindow

#print axioms GreenAPWindow.forward_pattern
#print axioms GreenAPWindow.backward_pattern
