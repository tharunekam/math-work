import Green14Search

namespace Green14Search.Staged

open Green14Packed.Sweep

/-- Force intermediate packed naturals once using the same kernel-reduction
barriers as the verified propagation primitives. The search is unchanged. -/
def propagate : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, red, blue => some (red, blue)
  | fuel + 1, red, blue =>
    stage (blue ||| redPass 1 red 108 0) fun bb =>
    pairStage (bluePass 1 bb 15 (red &&& bb) 0) fun bad forced =>
    stage (red ||| forced) fun rr =>
    if Green14Search.flagged (bad ||| (rr &&& bb)) then none
    else if rr = red ∧ bb = blue then some (rr, bb)
    else propagate fuel rr bb

theorem propagate_eq (fuel red blue : Nat) :
    propagate fuel red blue = Green14Search.propagate fuel red blue := by
  induction fuel generalizing red blue with
  | zero => rfl
  | succ fuel ih =>
    simp only [propagate, stage_eq, pairStage_eq, Green14Search.propagate, ih]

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

theorem visit_eq {σ : Type} (pick : σ → Nat → Nat → Option (Nat × σ))
    (sweeps depth : Nat) (hints : σ) (red blue : Nat) :
    visit pick sweeps depth hints red blue =
      Green14Search.visit pick sweeps depth hints red blue := by
  induction depth generalizing hints red blue with
  | zero => rfl
  | succ depth ih =>
    simp only [visit, propagate_eq, Green14Search.visit, ih]

end Green14Search.Staged
