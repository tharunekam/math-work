import ProfileTransfer

namespace SignedSphereProfile.Collar

def early : List Nat := [1123683, 1122278, 1120716, 1118986, 1117074, 1114970, 1112661, 1110139, 1107395, 1104425, 1101227, 1097804, 1094161, 1090311, 1086270, 1082062, 1077714, 1073258, 1068731, 1064173]
def late : List Nat := [1126077, 1124946, 1123683, 1122278, 1120716, 1118986, 1117074, 1114970, 1112661, 1110139, 1107395, 1104425, 1101227, 1097804, 1094161, 1090311, 1086270, 1082062, 1077714, 1073258, 1068731, 1064173]

theorem before_median_gap_21 {x u v y : Nat} (occupied : 0 < x)
    (pack : 606*x ≤ 233*u) (steps : Chain 1000000 early u v)
    (boundary : 59625*v ≤ 1000000*y) : x < y :=
  compare_occupied_ranks pack steps boundary (by decide) occupied

theorem after_median_gap_25 {x u v y : Nat} (occupied : 0 < x)
    (pack : 2311*x ≤ 1156*u) (steps : Chain 1000000 late u v)
    (boundary : 59625*v ≤ 1000000*y) : x < y :=
  compare_occupied_ranks pack steps boundary (by decide) occupied

theorem corner_and_half : 8^2 < (3:Nat)*5^2 ∧
    2*477*1000000=(59625:Nat)*16000 := by decide

theorem pressure_objective :
    let v : Nat := 300000000
    let u := v-7481*12665
    4*u*10000000 ≤ 16249529*(u+v) ∧
      12665*v*10000000 ≤ 752000*100000*(u+v) := by decide

end SignedSphereProfile.Collar

#print axioms SignedSphereProfile.Collar.before_median_gap_21
#print axioms SignedSphereProfile.Collar.after_median_gap_25
#print axioms SignedSphereProfile.Collar.corner_and_half
#print axioms SignedSphereProfile.Collar.pressure_objective
