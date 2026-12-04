import SignedDPLL
import MaskPropagation

namespace W40SignedDPLL

/-- The DIMACS variable number is preserved in the mask assignment.
A completed signed replay from the empty mask refutes the formula. -/
theorem mask_replay_refutes {C : Type} (next : Nat → C → Option (Nat × C))
    (cs : List Nat) (rounds fuel : Nat) (cursor : C)
    (accepted : (check next W40Mask.assign (W40Mask.close cs rounds) fuel 0 cursor 0).isSome = true) :
    ¬ ∃ v, W40Mask.FormulaSat v cs := by
  rintro ⟨v, hv⟩
  cases h : check next W40Mask.assign (W40Mask.close cs rounds) fuel 0 cursor 0 with
  | none => simp [h] at accepted
  | some t =>
    exact check_sound next W40Mask.assign (W40Mask.close cs rounds) v (W40Mask.Fits v)
      (fun _ _ _ hs hb => W40Mask.assign_sound hs hb)
      (fun s hs => W40Mask.close_sound hv rounds s hs)
      fuel 0 cursor 0 t h (W40Mask.empty_fits v)

private def nextList (_ : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | x :: xs => some (x,xs)

/-- A three-token signed tree splits on variable one, false branch first.
Its children contradict the four possible binary clauses on variables one and two. -/
theorem two_variable_smoke : ¬ ∃ v, W40Mask.FormulaSat v [20,36,24,40] :=
  mask_replay_refutes nextList [20,36,24,40] 3 2 [3,0,0] (by decide +kernel)

end W40SignedDPLL
