prelude
import Init.Omega

namespace SignedSphereProfile

/-- Lower multipliers in chronological order for a string of growing volumes. -/
inductive Chain (base : Nat) : List Nat → Nat → Nat → Prop where
  | nil (x : Nat) : Chain base [] x x
  | cons {w x y z : Nat} {ws : List Nat} (step : w * x ≤ base * y)
      (tail : Chain base ws y z) : Chain base (w :: ws) x z

def numerator : List Nat → Nat
  | [] => 1
  | w :: ws => w * numerator ws

def denominator (base : Nat) : List Nat → Nat
  | [] => 1
  | _ :: ws => base * denominator base ws

theorem compose {a b c d x y z : Nat}
    (h : a * x ≤ b * y) (k : c * y ≤ d * z) :
    (a * c) * x ≤ (b * d) * z := by
  calc
    (a * c) * x = c * (a * x) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    _ ≤ c * (b * y) := Nat.mul_le_mul_left _ h
    _ = b * (c * y) := Nat.mul_left_comm _ _ _
    _ ≤ b * (d * z) := Nat.mul_le_mul_left _ k
    _ = (b * d) * z := (Nat.mul_assoc _ _ _).symm

theorem Chain.bound {base : Nat} {ws : List Nat} {x y : Nat} (h : Chain base ws x y) :
    numerator ws * x ≤ denominator base ws * y := by
  induction h with
  | nil x => simp [numerator, denominator]
  | cons step tail ih => exact compose step ih

theorem strict_of_bound {a b x y : Nat}
    (h : a * x ≤ b * y) (strong : b < a) (positive : 0 < x) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hrev : y ≤ x := by omega
    have hle := Nat.mul_le_mul_left b hrev
    have hlt := Nat.mul_lt_mul_of_pos_right strong positive
    omega

theorem compare_occupied_ranks {base u v x y p q r s : Nat} {ws : List Nat}
    (pack : p * x ≤ q * u) (chain : Chain base ws u v) (boundary : r * v ≤ s * y)
    (gain : (q * denominator base ws) * s < (p * numerator ws) * r)
    (occupied : 0 < x) : x < y :=
  strict_of_bound (compose (compose pack chain.bound) boundary) gain occupied

def earlyWeights : List Nat :=
  [1089863, 1089339, 1088770, 1088155, 1087490, 1086772, 1085997, 1085163, 1084266, 1083302, 1082269, 1081164, 1079985, 1078728, 1077392, 1075975, 1074476, 1072895, 1071233, 1069490, 1067669, 1065772, 1063804, 1061769, 1059673, 1057523, 1055327, 1053093, 1050831, 1048550, 1046261, 1043974]

def lateWeights : List Nat :=
  [1090792, 1090347, 1089863, 1089339, 1088770, 1088155, 1087490, 1086772, 1085997, 1085163, 1084266, 1083302, 1082269, 1081164, 1079985, 1078728, 1077392, 1075975, 1074476, 1072895, 1071233, 1069490, 1067669, 1065772, 1063804, 1061769, 1059673, 1057523, 1055327, 1053093, 1050831, 1048550, 1046261, 1043974]

theorem strict_early_33 {x u v y : Nat} (occupied : 0 < x)
    (pack : 606 * x ≤ 233 * u) (steps : Chain 1000000 earlyWeights u v)
    (boundary : 417 * v ≤ 10000 * y) : x < y := by
  exact compare_occupied_ranks pack steps boundary (by decide) occupied

theorem strict_late_38 {x u v y : Nat} (occupied : 0 < x)
    (pack : 87835 * x ≤ 39304 * u) (steps : Chain 1000000 lateWeights u v)
    (boundary : 417 * v ≤ 10000 * y) : x < y := by
  exact compare_occupied_ranks pack steps boundary (by decide) occupied

end SignedSphereProfile

#print axioms SignedSphereProfile.compare_occupied_ranks
#print axioms SignedSphereProfile.strict_early_33
#print axioms SignedSphereProfile.strict_late_38
