import PropagationSound

namespace Green14Search

open Green14Packed.Sweep

/-- A mask with at least one set bit can close the current single lane. -/
def flagged (mask : Nat) : Bool := mask.testBit mask.log2

theorem unflagged {mask : Nat} (h : ClearLane 1 0 mask) : flagged mask ≠ true := by
  simpa only [flagged, Nat.mul_one, Nat.add_zero] using h mask.log2

/-- Sweep to quiescence or the fuel cap. A cap leaves an ordinary open state. -/
def propagate : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, red, blue => some (red, blue)
  | fuel + 1, red, blue =>
    let blueNext := blue ||| redPass 1 red 108 0
    let found := bluePass 1 blueNext 15 (red &&& blueNext) 0
    let redNext := red ||| found.2
    if flagged (found.1 ||| (redNext &&& blueNext)) then none
    else if redNext = red ∧ blueNext = blue then some (redNext, blueNext)
    else propagate fuel redNext blueNext

abbrev Consistent (color : Nat → Bool) (red blue : Nat) : Prop :=
  PlaneSound 1 0 color red true ∧ PlaneSound 1 0 color blue false

theorem propagate_sound (color : Nat → Bool)
    (noRed : NoRedTriples color) (noBlue : NoBlueRuns color)
    (fuel red blue : Nat) (good : Consistent color red blue) :
    ∃ rr bb, propagate fuel red blue = some (rr, bb) ∧ Consistent color rr bb := by
  induction fuel generalizing red blue with
  | zero => exact ⟨red, blue, rfl, good⟩
  | succ n ih =>
    obtain ⟨hr, hb, hc⟩ := sweep_sound (by decide : 0 < 1) good.1 good.2 noRed noBlue
    simp only [propagate, if_neg (unflagged hc)]
    split
    · exact ⟨_, _, rfl, hr, hb⟩
    · exact ih _ _ ⟨hr, hb⟩

def point (i : Nat) : Nat := 2 ^ i

theorem point_sound {color : Nat → Bool} {i : Nat} {v : Bool}
    (bound : i < 218) (known : color i = v) : PlaneSound 1 0 color (point i) v := by
  intro j bit
  simp [point, Nat.testBit_two_pow] at bit
  subst j
  exact ⟨bound, known⟩

/-- The picker is untrusted. It may choose any in-board site and advance its
state arbitrarily. Each successful call checks both color assignments. -/
def visit {σ : Type} (pick : σ → Nat → Nat → Option (Nat × σ)) (sweeps : Nat) :
    Nat → σ → Nat → Nat → Option σ
  | 0, _, _, _ => none
  | depth + 1, hints, red, blue =>
    match propagate sweeps red blue with
    | none => some hints
    | some (rr, bb) =>
      match pick hints rr bb with
      | none => none
      | some (site, rest) =>
        if site < 218 then
          match visit pick sweeps depth rest (rr ||| point site) bb with
          | none => none
          | some afterRed => visit pick sweeps depth afterRed rr (bb ||| point site)
        else none

theorem visit_sound {σ : Type} (pick : σ → Nat → Nat → Option (Nat × σ))
    (sweeps depth : Nat) (color : Nat → Bool)
    (noRed : NoRedTriples color) (noBlue : NoBlueRuns color)
    (hints : σ) (red blue : Nat) (good : Consistent color red blue) :
    visit pick sweeps depth hints red blue = none := by
  induction depth generalizing hints red blue with
  | zero => rfl
  | succ n ih =>
    obtain ⟨rr, bb, prop, hr, hb⟩ := propagate_sound color noRed noBlue sweeps red blue good
    simp only [visit, prop]
    cases chose : pick hints rr bb with
    | none => rfl
    | some pair =>
      rcases pair with ⟨site, rest⟩
      by_cases bound : site < 218
      · simp only [if_pos bound]
        cases shade : color site with
        | true =>
          rw [ih rest _ _ ⟨plane_or hr (point_sound bound shade), hb⟩]
        | false =>
          cases left : visit pick sweeps n rest (rr ||| point site) bb with
          | none => rfl
          | some next =>
            exact ih next _ _ ⟨hr, plane_or hb (point_sound bound shade)⟩
      · simp only [if_neg bound]

end Green14Search
