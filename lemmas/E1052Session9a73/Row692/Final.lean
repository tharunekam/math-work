import lemmas.E1052Session9a73.Row692.Checkpoints
import lemmas.E1052Session9a73.Row692.Batch000
import lemmas.E1052Session9a73.Row692.Batch001
import lemmas.E1052Session9a73.Row692.Batch002

/-!
# Complete original six-hole row 17041 from exact bounded segments

Session sess-20261214-0600-9a73 composes all 23 original-decoder transitions.
The total is 732 actions, including the three zero opcodes after the 729
explicitly encoded base-nine digits. The paths and numeric code are checked
at every segment; no unproved numerical premise enters this theorem.

Original mathematics, numeric verifier and certificate retain the authorship
recorded in PureNumericDefault and ced9's original CellSixHoles17041 source.
-/

namespace E1052Session9a73.Row692

open WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

/-- Symbolic endpoint transport keeps the exact frontier and both codes
explicit, without unfolding the original numerical run during assembly. -/
private theorem finish_frontier (P : Nat → Nat → Bool)
    (price : Nat → Fraction) (c : Config) (root : Item)
    (start finish : Option Path) (initial startCode finishCode : Nat)
    (hs : start = some []) (hf : finish = none)
    (hc : startCode = initial) (hz : finishCode = 0)
    (h : frontierResidual P price c root start startCode =
      frontierResidual P price c root finish finishCode) :
    residual P price c [root] initial = some 0 := by
  subst start
  subst finish
  subst startCode
  subst finishCode
  exact (frontierResidual_initial P price c root initial).symm.trans
    (h.trans (frontierResidual_terminal P price c root 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[54]? = some 17041 ∧
    sixHolesCells[54]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 17041 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (17041 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 17041 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 732 = 0 := by decide +kernel

/-- Every segment participates, ending only after all 732 original actions. -/
theorem complete_frontier : R path000 (codeAt 0) = R path023 (codeAt 732) := by
  calc
    R path000 (codeAt 0) = R path001 (codeAt 32) := transition000
    _ = R path002 (codeAt 64) := transition001
    _ = R path003 (codeAt 96) := transition002
    _ = R path004 (codeAt 128) := transition003
    _ = R path005 (codeAt 160) := transition004
    _ = R path006 (codeAt 192) := transition005
    _ = R path007 (codeAt 224) := transition006
    _ = R path008 (codeAt 256) := transition007
    _ = R path009 (codeAt 288) := transition008
    _ = R path010 (codeAt 320) := transition009
    _ = R path011 (codeAt 352) := transition010
    _ = R path012 (codeAt 384) := transition011
    _ = R path013 (codeAt 416) := transition012
    _ = R path014 (codeAt 448) := transition013
    _ = R path015 (codeAt 480) := transition014
    _ = R path016 (codeAt 512) := transition015
    _ = R path017 (codeAt 544) := transition016
    _ = R path018 (codeAt 576) := transition017
    _ = R path019 (codeAt 608) := transition018
    _ = R path020 (codeAt 640) := transition019
    _ = R path021 (codeAt 672) := transition020
    _ = R path022 (codeAt 704) := transition021
    _ = R path023 (codeAt 732) := transition022

/-- The chain returns the exact original residual computation with no work
and no certificate code remaining. -/
theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 17041 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 17041 53 cut))
      (makeConfig 17041 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 17041 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 17041 53 cut))
    (makeConfig 17041 53 .sixHoles) root path000 path023 initialCode
    (codeAt 0) (codeAt 732) rfl rfl initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 17041 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 17041 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 17041 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 17041 cell accepted

end E1052Session9a73.Row692
