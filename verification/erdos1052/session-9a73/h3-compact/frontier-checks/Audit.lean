import lemmas.E1052Session9a73.Frontier

open WitegForest H3ResidualF2f3 E1052Session9a73

example (P : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (fuel : Nat) (root : Item) (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (checked : checkFrontierSegment P price c fuel root
      startPath startCode finishPath finishCode = true) :
    ∃ pending final,
      frontier P price c root startPath = some pending ∧
      frontier P price c root finishPath = some final ∧
      advance P price c fuel pending startCode = some (final, finishCode) :=
  checkFrontierSegment_sound P price c fuel root startPath startCode finishPath finishCode checked

example (P : Nat → Nat → Bool) (w e : Nat) (mode : Mode) (cut fuel : Nat)
    (root : Item) (startPath : Option Path) (startCode : Nat)
    (finishPath : Option Path) (finishCode : Nat)
    (checked : checkCachedFrontierSegment P w e mode cut fuel root
      startPath startCode finishPath finishCode = true) :
    frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root startPath startCode =
      frontierResidual P
        (WitegRawTerminals.valueAt (makeConfig w e mode).tailCap
          (WitegDyadicFast.fastTable w e cut))
        (makeConfig w e mode) root finishPath finishCode :=
  checkCachedFrontierSegment_preserves_residual P w e mode cut fuel root
    startPath startCode finishPath finishCode checked

#print axioms E1052Session9a73.rebuild
#print axioms E1052Session9a73.rebuild_of_child_split
#print axioms E1052Session9a73.cachedFrontier_eq
#print axioms E1052Session9a73.frontierResidual_initial
#print axioms E1052Session9a73.frontierResidual_terminal
#print axioms E1052Session9a73.checkFrontierSegment_sound
#print axioms E1052Session9a73.checkFrontierSegment_preserves_residual
#print axioms E1052Session9a73.checkCachedFrontierSegment_eq
#print axioms E1052Session9a73.checkCachedFrontierSegment_preserves_residual
