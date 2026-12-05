import ProfileTransfer

namespace SignedSphereProfile.CuspRun

def early : List Nat := [1114441, 1113382, 1112212, 1110923, 1109506, 1107951, 1106251, 1104397, 1102382, 1100200, 1097845, 1095315, 1092610, 1089730, 1086682, 1083474, 1080116, 1076624, 1073017, 1069316, 1065547, 1061735, 1057909]
def late : List Nat := [1116264, 1115399, 1114441, 1113382, 1112212, 1110923, 1109506, 1107951, 1106251, 1104397, 1102382, 1100200, 1097845, 1095315, 1092610, 1089730, 1086682, 1083474, 1080116, 1076624, 1073017, 1069316, 1065547, 1061735, 1057909]

theorem strict_early_24 {x u v y : Nat} (occupied : 0 < x)
    (pack : 606*x ≤ 233*u) (steps : Chain 1000000 early u v)
    (boundary : 541*v ≤ 10000*y) : x < y :=
  compare_occupied_ranks pack steps boundary (by decide) occupied

theorem strict_late_28 {x u v y : Nat} (occupied : 0 < x)
    (pack : 2311*x ≤ 1156*u) (steps : Chain 1000000 late u v)
    (boundary : 541*v ≤ 10000*y) : x < y :=
  compare_occupied_ranks pack steps boundary (by decide) occupied

def weights : List Nat := [6967740, 3180991, 1805135, 1150668, 788654, 568019, 424138, 325508, 255256, 203678, 164867, 135063, 111782, 93330, 78522, 66508, 56668, 48539, 41774, 36106, 31329, 27279, 23830, 20879, 18343, 16155, 14262, 12619, 11187, 9936, 8841, 7880, 7034, 6288, 5629, 5046, 4529, 4069, 3661, 3297, 2972, 2681, 2421, 2189, 1980, 1793, 1624, 1473, 1337, 1214, 1103, 1003, 912, 830, 756, 689, 628, 573, 523, 478, 436, 399, 365, 333, 305, 279, 256, 234, 215, 197, 180, 166, 152, 139, 128, 118, 108, 99, 91, 84, 77, 71, 65, 60, 55, 51, 47, 43, 40, 37, 34, 31, 29, 27, 24, 23]
def weightedCost : Nat → List Nat → Nat
  | _, [] => 0
  | k, a::rest => (k+1)*a + weightedCost (k+1) rest

set_option maxRecDepth 1500 in
theorem law_and_cost : weights.length=96 ∧ weights.sum=2^24 ∧
    weightedCost 1 weights=77309028 := by decide

theorem collision_margin :
    65316*(4*224770485-439778743 : Nat) < 30000*1000000000 := by decide

theorem seed_population : 287245*100000000 ≤ 65316*439778743 := by decide

/-- The comparison is cleared to a common denominator, avoiding division
or subtraction on symbolic natural numbers. -/
theorem logarithmic_radius_margin :
    3*10000*1000000000 < 65316*439778743 + (76254-65316)*11661*10000 := by decide

end SignedSphereProfile.CuspRun
#print axioms SignedSphereProfile.CuspRun.strict_early_24
#print axioms SignedSphereProfile.CuspRun.strict_late_28
#print axioms SignedSphereProfile.CuspRun.law_and_cost
#print axioms SignedSphereProfile.CuspRun.collision_margin
#print axioms SignedSphereProfile.CuspRun.seed_population
#print axioms SignedSphereProfile.CuspRun.logarithmic_radius_margin
