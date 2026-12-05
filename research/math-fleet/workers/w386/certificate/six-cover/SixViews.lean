import SixBits
import PlanarGeometry
namespace W386SixCover

def seedX (i : Point) : Int :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 11
  | 4 => 14
  | 5 => 16
  | 6 => 18
  | 7 => 20
  | 8 => 46
  | 9 => 54
  | 10 => 66
  | 11 => 164
  | 12 => 174
  | 13 => 186
  | _ => 204

def seedY (i : Point) : Int :=
  match i.val with
  | 0 => 10
  | 1 => 0
  | 2 => 11
  | 3 => 53
  | 4 => 12
  | 5 => 1
  | 6 => 13
  | 7 => 2
  | 8 => 3
  | 9 => 4
  | 10 => 5
  | 11 => 6
  | 12 => 7
  | 13 => 8
  | _ => 9

def matrixA (i : Model) : Int :=
  match i.val with
  | 0 => 0
  | 1 => -3
  | 2 => 10
  | 3 => -2
  | 4 => -2
  | _ => 2

def matrixB (i : Model) : Int :=
  match i.val with
  | 0 => -1
  | 1 => -11
  | 2 => -263
  | 3 => -1
  | 4 => -11
  | _ => 11

def matrixC (i : Model) : Int :=
  match i.val with
  | 0 => 1
  | 1 => 11
  | 2 => 263
  | 3 => 1
  | 4 => 11
  | _ => 11

def matrixD (i : Model) : Int :=
  match i.val with
  | 0 => 0
  | 1 => -3
  | 2 => 10
  | 3 => -2
  | 4 => -2
  | _ => -2

def reindex0 (i : Point) : Point :=
  match i.val with
  | 0 => 3
  | 1 => 6
  | 2 => 4
  | 3 => 2
  | 4 => 0
  | 5 => 14
  | 6 => 13
  | 7 => 12
  | 8 => 11
  | 9 => 10
  | 10 => 9
  | 11 => 8
  | 12 => 7
  | 13 => 5
  | _ => 1

def reindex1 (i : Point) : Point :=
  match i.val with
  | 0 => 14
  | 1 => 13
  | 2 => 3
  | 3 => 12
  | 4 => 11
  | 5 => 10
  | 6 => 9
  | 7 => 6
  | 8 => 4
  | 9 => 8
  | 10 => 2
  | 11 => 0
  | 12 => 7
  | 13 => 5
  | _ => 1

def reindex2 (i : Point) : Point :=
  match i.val with
  | 0 => 3
  | 1 => 6
  | 2 => 4
  | 3 => 2
  | 4 => 0
  | 5 => 10
  | 6 => 9
  | 7 => 8
  | 8 => 14
  | 9 => 7
  | 10 => 13
  | 11 => 5
  | 12 => 12
  | 13 => 1
  | _ => 11

def reindex3 (i : Point) : Point :=
  match i.val with
  | 0 => 14
  | 1 => 13
  | 2 => 12
  | 3 => 11
  | 4 => 10
  | 5 => 9
  | 6 => 8
  | 7 => 3
  | 8 => 6
  | 9 => 7
  | 10 => 4
  | 11 => 5
  | 12 => 2
  | 13 => 0
  | _ => 1

def reindex4 (i : Point) : Point :=
  match i.val with
  | 0 => 3
  | 1 => 14
  | 2 => 13
  | 3 => 12
  | 4 => 11
  | 5 => 10
  | 6 => 6
  | 7 => 4
  | 8 => 9
  | 9 => 2
  | 10 => 8
  | 11 => 0
  | 12 => 7
  | 13 => 5
  | _ => 1

def reindex5 (i : Point) : Point :=
  match i.val with
  | 0 => 1
  | 1 => 5
  | 2 => 7
  | 3 => 0
  | 4 => 8
  | 5 => 2
  | 6 => 9
  | 7 => 4
  | 8 => 6
  | 9 => 10
  | 10 => 11
  | 11 => 12
  | 12 => 13
  | 13 => 14
  | _ => 3

def reindex (j : Model) (p : Point) : Point :=
  match j.val with
  | 0 => reindex0 p
  | 1 => reindex1 p
  | 2 => reindex2 p
  | 3 => reindex3 p
  | 4 => reindex4 p
  | _ => reindex5 p

def unindex0 (i : Point) : Point :=
  match i.val with
  | 0 => 4
  | 1 => 14
  | 2 => 3
  | 3 => 0
  | 4 => 2
  | 5 => 13
  | 6 => 1
  | 7 => 12
  | 8 => 11
  | 9 => 10
  | 10 => 9
  | 11 => 8
  | 12 => 7
  | 13 => 6
  | _ => 5

def unindex1 (i : Point) : Point :=
  match i.val with
  | 0 => 11
  | 1 => 14
  | 2 => 10
  | 3 => 2
  | 4 => 8
  | 5 => 13
  | 6 => 7
  | 7 => 12
  | 8 => 9
  | 9 => 6
  | 10 => 5
  | 11 => 4
  | 12 => 3
  | 13 => 1
  | _ => 0

def unindex2 (i : Point) : Point :=
  match i.val with
  | 0 => 4
  | 1 => 13
  | 2 => 3
  | 3 => 0
  | 4 => 2
  | 5 => 11
  | 6 => 1
  | 7 => 9
  | 8 => 7
  | 9 => 6
  | 10 => 5
  | 11 => 14
  | 12 => 12
  | 13 => 10
  | _ => 8

def unindex3 (i : Point) : Point :=
  match i.val with
  | 0 => 13
  | 1 => 14
  | 2 => 12
  | 3 => 7
  | 4 => 10
  | 5 => 11
  | 6 => 8
  | 7 => 9
  | 8 => 6
  | 9 => 5
  | 10 => 4
  | 11 => 3
  | 12 => 2
  | 13 => 1
  | _ => 0

def unindex4 (i : Point) : Point :=
  match i.val with
  | 0 => 11
  | 1 => 14
  | 2 => 9
  | 3 => 0
  | 4 => 7
  | 5 => 13
  | 6 => 6
  | 7 => 12
  | 8 => 10
  | 9 => 8
  | 10 => 5
  | 11 => 4
  | 12 => 3
  | 13 => 2
  | _ => 1

def unindex5 (i : Point) : Point :=
  match i.val with
  | 0 => 3
  | 1 => 0
  | 2 => 5
  | 3 => 14
  | 4 => 7
  | 5 => 1
  | 6 => 8
  | 7 => 2
  | 8 => 4
  | 9 => 6
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | _ => 13

def unindex (j : Model) (p : Point) : Point :=
  match j.val with
  | 0 => unindex0 p
  | 1 => unindex1 p
  | 2 => unindex2 p
  | 3 => unindex3 p
  | 4 => unindex4 p
  | _ => unindex5 p

def X0 (i : Point) : Int :=
  match i.val with
  | 0 => -53
  | 1 => -13
  | 2 => -12
  | 3 => -11
  | 4 => -10
  | 5 => -9
  | 6 => -8
  | 7 => -7
  | 8 => -6
  | 9 => -5
  | 10 => -4
  | 11 => -3
  | 12 => -2
  | 13 => -1
  | _ => 0

def X1 (i : Point) : Int :=
  match i.val with
  | 0 => -711
  | 1 => -646
  | 2 => -616
  | 3 => -599
  | 4 => -558
  | 5 => -253
  | 6 => -206
  | 7 => -197
  | 8 => -174
  | 9 => -171
  | 10 => -145
  | 11 => -110
  | 12 => -82
  | 13 => -59
  | _ => -12

def X2 (i : Point) : Int :=
  match i.val with
  | 0 => -13829
  | 1 => -3239
  | 2 => -3016
  | 3 => -2813
  | 4 => -2630
  | 5 => -655
  | 6 => -512
  | 7 => -329
  | 8 => -327
  | 9 => -326
  | 10 => -244
  | 11 => -103
  | 12 => -101
  | 13 => 40
  | _ => 62

def X3 (i : Point) : Int :=
  match i.val with
  | 0 => -417
  | 1 => -380
  | 2 => -355
  | 3 => -334
  | 4 => -137
  | 5 => -112
  | 6 => -95
  | 7 => -75
  | 8 => -49
  | 9 => -42
  | 10 => -40
  | 11 => -33
  | 12 => -27
  | 13 => -10
  | _ => -8

def X4 (i : Point) : Int :=
  match i.val with
  | 0 => -605
  | 1 => -507
  | 2 => -460
  | 3 => -425
  | 4 => -394
  | 5 => -187
  | 6 => -179
  | 7 => -160
  | 8 => -152
  | 9 => -137
  | 10 => -125
  | 11 => -110
  | 12 => -62
  | 13 => -43
  | _ => -8

def X5 (i : Point) : Int :=
  match i.val with
  | 0 => 8
  | 1 => 43
  | 2 => 62
  | 3 => 110
  | 4 => 125
  | 5 => 137
  | 6 => 152
  | 7 => 160
  | 8 => 179
  | 9 => 187
  | 10 => 394
  | 11 => 425
  | 12 => 460
  | 13 => 507
  | _ => 605

def X (j : Model) (p : Point) : Int :=
  match j.val with
  | 0 => X0 p
  | 1 => X1 p
  | 2 => X2 p
  | 3 => X3 p
  | 4 => X4 p
  | _ => X5 p

def Y0 (i : Point) : Int :=
  match i.val with
  | 0 => 11
  | 1 => 18
  | 2 => 14
  | 3 => 8
  | 4 => 0
  | 5 => 204
  | 6 => 186
  | 7 => 174
  | 8 => 164
  | 9 => 66
  | 10 => 54
  | 11 => 46
  | 12 => 20
  | 13 => 16
  | _ => 4

def Y1 (i : Point) : Int :=
  match i.val with
  | 0 => 2217
  | 1 => 2022
  | 2 => -38
  | 3 => 1893
  | 4 => 1786
  | 5 => 711
  | 6 => 582
  | 7 => 159
  | 8 => 118
  | 9 => 497
  | 10 => 55
  | 11 => -30
  | 12 => 214
  | 13 => 173
  | _ => 44

def Y2 (i : Point) : Int :=
  match i.val with
  | 0 => 3423
  | 1 => 4864
  | 2 => 3802
  | 3 => 2214
  | 4 => 100
  | 5 => 17408
  | 6 => 14242
  | 7 => 12128
  | 8 => 53742
  | 9 => 5280
  | 10 => 48998
  | 11 => 4218
  | 12 => 45832
  | 13 => 1052
  | _ => 43192

def Y3 (i : Point) : Int :=
  match i.val with
  | 0 => 186
  | 1 => 170
  | 2 => 160
  | 3 => 152
  | 4 => 56
  | 5 => 46
  | 6 => 40
  | 7 => -95
  | 8 => -8
  | 9 => 16
  | 10 => -10
  | 11 => 14
  | 12 => -14
  | 13 => -20
  | _ => 4

def Y4 (i : Point) : Int :=
  match i.val with
  | 0 => 15
  | 1 => 2226
  | 2 => 2030
  | 3 => 1900
  | 4 => 1792
  | 5 => 716
  | 6 => 172
  | 7 => 130
  | 8 => 586
  | 9 => 66
  | 10 => 500
  | 11 => -20
  | 12 => 216
  | 13 => 174
  | _ => 44

def Y5 (i : Point) : Int :=
  match i.val with
  | 0 => 44
  | 1 => 174
  | 2 => 216
  | 3 => -20
  | 4 => 500
  | 5 => 66
  | 6 => 586
  | 7 => 130
  | 8 => 172
  | 9 => 716
  | 10 => 1792
  | 11 => 1900
  | 12 => 2030
  | 13 => 2226
  | _ => 15

def Y (j : Model) (p : Point) : Int :=
  match j.val with
  | 0 => Y0 p
  | 1 => Y1 p
  | 2 => Y2 p
  | 3 => Y3 p
  | 4 => Y4 p
  | _ => Y5 p

def cap0 (i : Model) : Point :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 7
  | 4 => 0
  | _ => 3

def cap1 (i : Model) : Point :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | 3 => 8
  | 4 => 1
  | _ => 4

def cap2 (i : Model) : Point :=
  match i.val with
  | 0 => 2
  | 1 => 4
  | 2 => 2
  | 3 => 10
  | 4 => 2
  | _ => 10

def cap3 (i : Model) : Point :=
  match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 3
  | 3 => 12
  | 4 => 5
  | _ => 11

def cap4 (i : Model) : Point :=
  match i.val with
  | 0 => 4
  | 1 => 7
  | 2 => 4
  | 3 => 13
  | 4 => 6
  | _ => 14

def view (j : Model) : Coloring := W386Planar.oriented (X j) (Y j)

theorem seed_transform : ∀ (j : Model) (p : Point),
    X j p = matrixA j * seedX (reindex j p) + matrixB j * seedY (reindex j p) ∧
    Y j p = matrixC j * seedX (reindex j p) + matrixD j * seedY (reindex j p) := by decide +kernel

theorem reindex_inverse : ∀ (j : Model) (p : Point),
    unindex j (reindex j p) = p ∧ reindex j (unindex j p) = p := by decide +kernel

theorem similarity : ∀ j : Model,
    matrixA j * matrixC j + matrixB j * matrixD j = 0 ∧
    matrixA j ^ 2 + matrixB j ^ 2 = matrixC j ^ 2 + matrixD j ^ 2 ∧
    matrixA j * matrixD j - matrixB j * matrixC j ≠ 0 := by decide +kernel

def Checked (j : Model) : Prop :=
  ∀ a b : Point, a < b → ∀ c : Point, b < c →
    W386Planar.det (X j) (Y j) a b c ≠ 0 ∧ model j a b c = view j a b c
instance (j : Model) : Decidable (Checked j) := inferInstanceAs (Decidable (∀ a b : Point, a < b → ∀ c : Point, b < c →
    W386Planar.det (X j) (Y j) a b c ≠ 0 ∧ model j a b c = view j a b c))

end W386SixCover
