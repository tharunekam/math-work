import lemmas.E1052SessionB3e8.Row841Compact.Block00
import lemmas.E1052SessionB3e8.Row841Compact.Block01
import lemmas.E1052SessionB3e8.Row841Compact.Block02
import lemmas.E1052SessionB3e8.Row841Compact.Block03
import lemmas.E1052SessionB3e8.Row841Compact.Block04
import lemmas.E1052SessionB3e8.Row841Compact.Block05
import lemmas.E1052SessionB3e8.Row841Compact.Block06
import lemmas.E1052SessionB3e8.Row841Compact.Block07
import lemmas.E1052SessionB3e8.Row841Compact.Block08
import lemmas.E1052SessionB3e8.Row841Compact.Block09
import lemmas.E1052SessionB3e8.Row841Compact.Block10
import lemmas.E1052SessionB3e8.Row841Compact.Block11
import lemmas.E1052SessionB3e8.Row841Compact.Block12
import lemmas.E1052SessionB3e8.Row841Compact.Block13
import lemmas.E1052SessionB3e8.Row841Compact.Block14

/-! Compact exact frontier proof for the already-proved original Row841.
Representation/assembly: sess-20261214-0606-b3e8. Frontier reconstruction and
original row proof: sess-20261214-0600-9a73. Original mathematics, certificate,
residual composition and adapter retain all credits in the unchanged imports.
Every original action, child, right sibling, depth and code remains checked. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

namespace E1052SessionB3e8.Row841Compact
open E1052Session9a73 WitegForest WitegNumericInstructions WitegRejectedCover H3ResidualF2f3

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
theorem position : sixHoleRows[32]? = some 10321 ∧
    sixHolesCells[32]? = some cell := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem configuration_valid : (makeConfig 10321 53 .sixHoles).valid = true := by
  decide +kernel

theorem base_positive : 0 < (10321 : Nat) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem cutoff_gt_four : 4 < cut := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem denominator_positive : 0 < (makeConfig 10321 53 .sixHoles).tailCap.den := by
  decide +kernel

theorem initial_code : codeAt 0 = initialCode := by
  simp only [codeAt, Nat.pow_zero, Nat.div_one]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem terminal_code : codeAt 3837 = 0 := by decide +kernel

theorem complete_frontier : R (path 0) (codeAt (steps 0)) =
    R (path 120) (codeAt (steps 120)) := by
  calc
    R (path 0) (codeAt (steps 0)) = R (path 8) (codeAt (steps 8)) :=
      claims_preserve_frontier 0 8 block00
    _ = R (path 16) (codeAt (steps 16)) :=
      claims_preserve_frontier 8 8 block01
    _ = R (path 24) (codeAt (steps 24)) :=
      claims_preserve_frontier 16 8 block02
    _ = R (path 32) (codeAt (steps 32)) :=
      claims_preserve_frontier 24 8 block03
    _ = R (path 40) (codeAt (steps 40)) :=
      claims_preserve_frontier 32 8 block04
    _ = R (path 48) (codeAt (steps 48)) :=
      claims_preserve_frontier 40 8 block05
    _ = R (path 56) (codeAt (steps 56)) :=
      claims_preserve_frontier 48 8 block06
    _ = R (path 64) (codeAt (steps 64)) :=
      claims_preserve_frontier 56 8 block07
    _ = R (path 72) (codeAt (steps 72)) :=
      claims_preserve_frontier 64 8 block08
    _ = R (path 80) (codeAt (steps 80)) :=
      claims_preserve_frontier 72 8 block09
    _ = R (path 88) (codeAt (steps 88)) :=
      claims_preserve_frontier 80 8 block10
    _ = R (path 96) (codeAt (steps 96)) :=
      claims_preserve_frontier 88 8 block11
    _ = R (path 104) (codeAt (steps 104)) :=
      claims_preserve_frontier 96 8 block12
    _ = R (path 112) (codeAt (steps 112)) :=
      claims_preserve_frontier 104 8 block13
    _ = R (path 120) (codeAt (steps 120)) :=
      claims_preserve_frontier 112 8 block14

theorem residual_closed :
    residual WitegSingleExceptions.filter
      (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
        (WitegDyadicFast.fastTable 10321 53 cut))
      (makeConfig 10321 53 .sixHoles) [root] initialCode = some 0 :=
  finish_frontier WitegSingleExceptions.filter
    (WitegRawTerminals.valueAt (makeConfig 10321 53 .sixHoles).tailCap
      (WitegDyadicFast.fastTable 10321 53 cut))
    (makeConfig 10321 53 .sixHoles) root (path 0) (path 120) initialCode
    (codeAt 0) (codeAt 3837) (by decide +kernel) (by decide +kernel) initial_code terminal_code complete_frontier

/-- The unchanged original packed Boolean test, proved from exact segments. -/
theorem accepted : test .sixHoles 10321 cell = true := by
  have result := residual_closed
  unfold cut root initialCode at result
  exact test_of_residual .sixHoles 10321 cell configuration_valid base_positive
    cutoff_gt_four denominator_positive result

/-- The original search tree has no unresolved node. -/
theorem closed : (searchMode 10321 53 .sixHoles).unresolved = 0 :=
  single .sixHoles 10321 cell accepted

#print axioms position
#print axioms configuration_valid
#print axioms base_positive
#print axioms cutoff_gt_four
#print axioms denominator_positive
#print axioms initial_code
#print axioms terminal_code
#print axioms complete_frontier
#print axioms residual_closed
#print axioms accepted
#print axioms closed
end E1052SessionB3e8.Row841Compact
