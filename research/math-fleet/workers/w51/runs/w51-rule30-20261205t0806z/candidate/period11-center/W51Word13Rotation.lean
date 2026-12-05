import W51Word13Physical

namespace W51.Word13

/-- Every phase rotation of the eleven-symbol repetition containing black
cells at residues 0, 2, and 3 is excluded at every possible onset. -/
theorem excludes_rotation (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (N rotation : Nat) :
    ¬ (∀ t : Nat, s (N+t) 0=phaseBit ((t+rotation)%11)) := by
  intro follows
  let shift := 11-rotation%11
  apply excluded s start update (N+shift)
  intro t
  have h := follows (shift+t)
  simpa only [show N+(shift+t)=N+shift+t by omega,
    show (shift+t+rotation)%11=t%11 by dsimp [shift]; omega] using h

#print axioms excludes_rotation
end W51.Word13
