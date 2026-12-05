import Init

namespace W122.TransposeMarks

def Mark (a b c x y : Nat) : Prop :=
  (1+a*x)*(1+b*x)*(1+c*x) = y^2

instance (a b c x y : Nat) : Decidable (Mark a b c x y) :=
  inferInstanceAs (Decidable ((1+a*x)*(1+b*x)*(1+c*x) = y^2))

theorem marks_2_3_1199 :
    (2 : Nat) < 3 ∧
    (3 : Nat) < 1199 ∧
    0 < (1 : Nat) ∧
    (1 : Nat) < 40 ∧
    (40 : Nat) < 199 ∧
    (199 : Nat) < 3960 ∧
    Mark 2 3 1199 1 120 ∧
    Mark 2 3 1199 40 21681 ∧
    Mark 2 3 1199 199 238602 ∧
    Mark 2 3 1199 3960 21138479 := by decide
#print axioms marks_2_3_1199

theorem marks_1_24_2047 :
    (1 : Nat) < 24 ∧
    (24 : Nat) < 2047 ∧
    0 < (1 : Nat) ∧
    (1 : Nat) < 92 ∧
    (92 : Nat) < 3480 ∧
    (3480 : Nat) < 5588 ∧
    Mark 1 24 2047 1 320 ∧
    Mark 1 24 2047 92 196695 ∧
    Mark 1 24 2047 3480 45509119 ∧
    Mark 1 24 2047 5588 92595447 := by decide
#print axioms marks_1_24_2047

theorem marks_1_7_69168 :
    (1 : Nat) < 7 ∧
    (7 : Nat) < 69168 ∧
    0 < (1 : Nat) ∧
    (1 : Nat) < 120 ∧
    (120 : Nat) < 1921 ∧
    (1921 : Nat) < 9880 ∧
    Mark 1 7 69168 1 1052 ∧
    Mark 1 7 69168 120 919039 ∧
    Mark 1 7 69168 1921 58603268 ∧
    Mark 1 7 69168 9880 683379841 := by decide
#print axioms marks_1_7_69168

theorem marks_7_8_28799 :
    (7 : Nat) < 8 ∧
    (8 : Nat) < 28799 ∧
    0 < (1 : Nat) ∧
    (1 : Nat) < 120 ∧
    (120 : Nat) < 514 ∧
    (514 : Nat) < 107880 ∧
    Mark 7 8 28799 1 1440 ∧
    Mark 7 8 28799 120 1671241 ∧
    Mark 7 8 28799 514 14802687 ∧
    Mark 7 8 28799 107880 44998150439 := by decide
#print axioms marks_7_8_28799

theorem marks_1_13_266 :
    (1 : Nat) < 13 ∧
    (13 : Nat) < 266 ∧
    0 < (5 : Nat) ∧
    (5 : Nat) < 48 ∧
    (48 : Nat) < 191 ∧
    (191 : Nat) < 3173 ∧
    Mark 1 13 266 5 726 ∧
    Mark 1 13 266 48 19775 ∧
    Mark 1 13 266 191 155664 ∧
    Mark 1 13 266 3173 10512150 := by decide
#print axioms marks_1_13_266

theorem marks_3_29_237629 :
    (3 : Nat) < 29 ∧
    (29 : Nat) < 237629 ∧
    0 < (1 : Nat) ∧
    (1 : Nat) < 11 ∧
    (11 : Nat) < 2731 ∧
    (2731 : Nat) < 316075 ∧
    Mark 3 29 237629 1 5340 ∧
    Mark 3 29 237629 11 168640 ∧
    Mark 3 29 237629 2731 648964800 ∧
    Mark 3 29 237629 316075 807969225024 := by decide
#print axioms marks_3_29_237629

theorem marks_1_2_1217711 :
    (1 : Nat) < 2 ∧
    (2 : Nat) < 1217711 ∧
    0 < (4 : Nat) ∧
    (4 : Nat) < 220 ∧
    (220 : Nat) < 1104 ∧
    (1104 : Nat) < 608854 ∧
    Mark 1 2 1217711 4 14805 ∧
    Mark 1 2 1217711 220 5109741 ∧
    Mark 1 2 1217711 1104 57284305 ∧
    Mark 1 2 1217711 608854 741408213195 := by decide
#print axioms marks_1_2_1217711

end W122.TransposeMarks
