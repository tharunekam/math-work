import PropagationSound

/-! External exact-type and transitive-axiom checks for one propagation sweep. -/
open Green14Packed.Sweep

example {w lane r b : Nat} {c : Nat → Bool}
    (hl : lane < w) (hr : PlaneSound w lane c r true)
    (hb : PlaneSound w lane c b false) (noRed : NoRedTriples c)
    (noBlue : NoBlueRuns c) :
    let nextBlue := b ||| redPass w r 108 0
    let found := bluePass w nextBlue 15 (r &&& nextBlue) 0
    let nextRed := r ||| found.2
    PlaneSound w lane c nextRed true ∧ PlaneSound w lane c nextBlue false ∧
      (∀ p : Nat, (found.1 ||| (nextRed &&& nextBlue)).testBit (p*w+lane) ≠ true) :=
  _root_.Green14Packed.Sweep.sweep_sound hl hr hb noRed noBlue

example {w lane r b : Nat} {c : Nat → Bool}
    (hl : lane < w) (h : LaneCompatible w lane c r b) :
    PlaneSound w lane c (r &&& Green14Packed.lowMask (218*w)) true ∧
    PlaneSound w lane c (b &&& Green14Packed.lowMask (218*w)) false :=
  _root_.Green14Packed.Sweep.clip_planes hl h

#print axioms Green14Packed.Sweep.stage_eq
#print axioms Green14Packed.Sweep.pairStage_eq
#print axioms Green14Packed.Sweep.blueWindow_eq
#print axioms Green14Packed.Sweep.expand_eq
#print axioms Green14Packed.Sweep.clip_planes
#print axioms Green14Packed.Sweep.overlap_clear
#print axioms Green14Packed.Sweep.redStep_sound
#print axioms Green14Packed.Sweep.redPass_sound
#print axioms Green14Packed.Sweep.allBlue_clear
#print axioms Green14Packed.Sweep.almostRed_sound
#print axioms Green14Packed.Sweep.bluePass_sound
#print axioms Green14Packed.Sweep.sweep_sound
