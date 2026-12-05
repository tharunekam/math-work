import ErdosSpencerArithmetic

namespace Erdos77Spencer.Numeric

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cutoff_5 : criterion 5 5 ∧ ∀m,criterion m 5→m≤5 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_6 : criterion 11 6 ∧ ∀m,criterion m 6→m≤11 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_7 : criterion 20 7 ∧ ∀m,criterion m 7→m≤20 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_8 : criterion 34 8 ∧ ∀m,criterion m 8→m≤34 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_9 : criterion 58 9 ∧ ∀m,criterion m 9→m≤58 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_10 : criterion 95 10 ∧ ∀m,criterion m 10→m≤95 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_11 : criterion 154 11 ∧ ∀m,criterion m 11→m≤154 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_12 : criterion 246 12 ∧ ∀m,criterion m 12→m≤246 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_13 : criterion 387 13 ∧ ∀m,criterion m 13→m≤387 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_14 : criterion 605 14 ∧ ∀m,criterion m 14→m≤605 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_15 : criterion 938 15 ∧ ∀m,criterion m 15→m≤938 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_16 : criterion 1444 16 ∧ ∀m,criterion m 16→m≤1444 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_17 : criterion 2209 17 ∧ ∀m,criterion m 17→m≤2209 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_18 : criterion 3364 18 ∧ ∀m,criterion m 18→m≤3364 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_19 : criterion 5099 19 ∧ ∀m,criterion m 19→m≤5099 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

theorem cutoff_20 : criterion 7696 20 ∧ ∀m,criterion m 20→m≤7696 :=
  cutoff_of_neighbor _ _ (by decide) (by decide)

end Erdos77Spencer.Numeric

#print axioms Erdos77Spencer.Numeric.cutoff_5
#print axioms Erdos77Spencer.Numeric.cutoff_6
#print axioms Erdos77Spencer.Numeric.cutoff_7
#print axioms Erdos77Spencer.Numeric.cutoff_8
#print axioms Erdos77Spencer.Numeric.cutoff_9
#print axioms Erdos77Spencer.Numeric.cutoff_10
#print axioms Erdos77Spencer.Numeric.cutoff_11
#print axioms Erdos77Spencer.Numeric.cutoff_12
#print axioms Erdos77Spencer.Numeric.cutoff_13
#print axioms Erdos77Spencer.Numeric.cutoff_14
#print axioms Erdos77Spencer.Numeric.cutoff_15
#print axioms Erdos77Spencer.Numeric.cutoff_16
#print axioms Erdos77Spencer.Numeric.cutoff_17
#print axioms Erdos77Spencer.Numeric.cutoff_18
#print axioms Erdos77Spencer.Numeric.cutoff_19
#print axioms Erdos77Spencer.Numeric.cutoff_20
