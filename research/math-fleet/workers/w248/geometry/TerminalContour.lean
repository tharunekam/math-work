import Init

/-! Kernel certificate for the color 0/1/2 contours of the projective modular
Cayley graph. The finite local test is separated from its soundness proof:
after the row checks, induction on a rooted contour supplies the lower bound. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace CayleyGrowth.TerminalContour

private def values : Array (Array Nat) := #[
  #[0,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[0,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[0,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[0,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,7,8,8,9,10,11,12,12],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,7,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[1,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,6,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[1,3,4,5,6,6,7,8,8,9,10,11,12,12],
  #[1,3,4,5,6,6,7,8,8,9,10,11,12,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,6,6,6,7,8,8,9,10,10,11,12,13],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,4,5,6,7,7,7,9,9,10,11,12,13,13],
  #[255,4,5,6,7,7,7,9,9,10,11,12,13,13],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,4,5,6,7,7,7,9,9,10,11,12,13,13],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[2,5,6,7,8,8,8,10,10,11,12,13,14,14],
  #[2,5,6,7,8,8,8,10,10,11,12,13,14,14],
  #[255,4,5,6,7,7,7,9,9,10,11,12,13,13],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[2,5,6,7,8,8,8,10,10,11,12,13,14,14],
  #[2,5,6,7,8,8,8,10,10,11,12,13,14,14],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,5,6,7,7,8,9,10,11,11],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,2,3,4,5,6,6,7,8,8,9,10,11,12],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,2,3,4,4,4,6,6,7,8,9,10,10],
  #[255,255,2,3,4,4,5,6,7,8,8,9,10,10],
  #[255,255,2,3,4,4,5,6,7,8,8,9,10,10],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,2,3,4,4,5,6,7,8,8,9,10,10],
  #[255,255,2,4,4,5,6,7,8,8,9,10,10,11],
  #[255,255,2,4,4,5,6,7,8,8,9,10,10,11],
  #[255,255,255,255,255,255,255,255,255,255,255,255,255,255],
  #[255,255,2,3,4,4,5,6,7,8,8,9,10,10],
  #[255,255,2,4,4,5,6,7,8,8,9,10,10,11],
  #[255,255,2,4,4,5,6,7,8,8,9,10,10,11]
]

def lower (state high : Nat) : Nat := values[state]![high]!

private def state (a b u v : Nat) : Nat := ((3*a+b)*4+u)*4+v

private def flag (a b : Nat) : Nat := if a == 2 && b == 2 then 3 else a

private def colorCount (a b c : Nat) : Nat :=
  (if a == c then 1 else 0) + (if b == c then 1 else 0)

private def validDart (a b u v : Nat) : Bool :=
  let x := min 2 u
  let y := min 2 v
  let sees := fun c => b == c || x == c || y == c
  if a == 0 then !(sees 2)
  else if a == 2 then sees 1 && !(sees 0)
  else sees 0 && sees 2 && !(u == 3 && v == 3)

structure Branch where
  legal : Bool
  left : Nat
  right : Nat
  highs : Nat
  lows : Nat

def branch (z t : Nat) : Branch :=
  let a := z / 48
  let b := (z / 16) % 3
  let u := (z / 4) % 4
  let v := z % 4
  let c := t / 27
  let d := (t / 9) % 3
  let e := (t / 3) % 3
  let f := t % 3
  ⟨validDart a b u (flag f e) && validDart b a v (flag c d),
   state c d (flag b a) (flag e f), state e f (flag d c) (flag a b),
   colorCount a b 2, colorCount a b 1⟩

private def clause (z : Nat) (v : Branch) (i j : Nat) : Bool :=
  let k := v.highs + i + j
  if k < 14 then decide (lower z k ≤ v.lows + lower v.left i + lower v.right j)
  else true

private def row (z : Nat) : Bool :=
  (List.range 81).all fun t =>
    let v := branch z t
    if v.legal then
      (List.range 14).all fun i => (List.range 14).all fun j => clause z v i j
    else true

private theorem row_0 : row 0 = true := by decide
private theorem row_1 : row 1 = true := by decide
private theorem row_2 : row 2 = true := by decide
private theorem row_3 : row 3 = true := by decide
private theorem row_4 : row 4 = true := by decide
private theorem row_5 : row 5 = true := by decide
private theorem row_6 : row 6 = true := by decide
private theorem row_7 : row 7 = true := by decide
private theorem row_8 : row 8 = true := by decide
private theorem row_9 : row 9 = true := by decide
private theorem row_10 : row 10 = true := by decide
private theorem row_11 : row 11 = true := by decide
private theorem row_12 : row 12 = true := by decide
private theorem row_13 : row 13 = true := by decide
private theorem row_14 : row 14 = true := by decide
private theorem row_15 : row 15 = true := by decide
private theorem row_16 : row 16 = true := by decide
private theorem row_17 : row 17 = true := by decide
private theorem row_18 : row 18 = true := by decide
private theorem row_19 : row 19 = true := by decide
private theorem row_20 : row 20 = true := by decide
private theorem row_21 : row 21 = true := by decide
private theorem row_22 : row 22 = true := by decide
private theorem row_23 : row 23 = true := by decide
private theorem row_24 : row 24 = true := by decide
private theorem row_25 : row 25 = true := by decide
private theorem row_26 : row 26 = true := by decide
private theorem row_27 : row 27 = true := by decide
private theorem row_28 : row 28 = true := by decide
private theorem row_29 : row 29 = true := by decide
private theorem row_30 : row 30 = true := by decide
private theorem row_31 : row 31 = true := by decide
private theorem row_32 : row 32 = true := by decide
private theorem row_33 : row 33 = true := by decide
private theorem row_34 : row 34 = true := by decide
private theorem row_35 : row 35 = true := by decide
private theorem row_36 : row 36 = true := by decide
private theorem row_37 : row 37 = true := by decide
private theorem row_38 : row 38 = true := by decide
private theorem row_39 : row 39 = true := by decide
private theorem row_40 : row 40 = true := by decide
private theorem row_41 : row 41 = true := by decide
private theorem row_42 : row 42 = true := by decide
private theorem row_43 : row 43 = true := by decide
private theorem row_44 : row 44 = true := by decide
private theorem row_45 : row 45 = true := by decide
private theorem row_46 : row 46 = true := by decide
private theorem row_47 : row 47 = true := by decide
private theorem row_48 : row 48 = true := by decide
private theorem row_49 : row 49 = true := by decide
private theorem row_50 : row 50 = true := by decide
private theorem row_51 : row 51 = true := by decide
private theorem row_52 : row 52 = true := by decide
private theorem row_53 : row 53 = true := by decide
private theorem row_54 : row 54 = true := by decide
private theorem row_55 : row 55 = true := by decide
private theorem row_56 : row 56 = true := by decide
private theorem row_57 : row 57 = true := by decide
private theorem row_58 : row 58 = true := by decide
private theorem row_59 : row 59 = true := by decide
private theorem row_60 : row 60 = true := by decide
private theorem row_61 : row 61 = true := by decide
private theorem row_62 : row 62 = true := by decide
private theorem row_63 : row 63 = true := by decide
private theorem row_64 : row 64 = true := by decide
private theorem row_65 : row 65 = true := by decide
private theorem row_66 : row 66 = true := by decide
private theorem row_67 : row 67 = true := by decide
private theorem row_68 : row 68 = true := by decide
private theorem row_69 : row 69 = true := by decide
private theorem row_70 : row 70 = true := by decide
private theorem row_71 : row 71 = true := by decide
private theorem row_72 : row 72 = true := by decide
private theorem row_73 : row 73 = true := by decide
private theorem row_74 : row 74 = true := by decide
private theorem row_75 : row 75 = true := by decide
private theorem row_76 : row 76 = true := by decide
private theorem row_77 : row 77 = true := by decide
private theorem row_78 : row 78 = true := by decide
private theorem row_79 : row 79 = true := by decide
private theorem row_80 : row 80 = true := by decide
private theorem row_81 : row 81 = true := by decide
private theorem row_82 : row 82 = true := by decide
private theorem row_83 : row 83 = true := by decide
private theorem row_84 : row 84 = true := by decide
private theorem row_85 : row 85 = true := by decide
private theorem row_86 : row 86 = true := by decide
private theorem row_87 : row 87 = true := by decide
private theorem row_88 : row 88 = true := by decide
private theorem row_89 : row 89 = true := by decide
private theorem row_90 : row 90 = true := by decide
private theorem row_91 : row 91 = true := by decide
private theorem row_92 : row 92 = true := by decide
private theorem row_93 : row 93 = true := by decide
private theorem row_94 : row 94 = true := by decide
private theorem row_95 : row 95 = true := by decide
private theorem row_96 : row 96 = true := by decide
private theorem row_97 : row 97 = true := by decide
private theorem row_98 : row 98 = true := by decide
private theorem row_99 : row 99 = true := by decide
private theorem row_100 : row 100 = true := by decide
private theorem row_101 : row 101 = true := by decide
private theorem row_102 : row 102 = true := by decide
private theorem row_103 : row 103 = true := by decide
private theorem row_104 : row 104 = true := by decide
private theorem row_105 : row 105 = true := by decide
private theorem row_106 : row 106 = true := by decide
private theorem row_107 : row 107 = true := by decide
private theorem row_108 : row 108 = true := by decide
private theorem row_109 : row 109 = true := by decide
private theorem row_110 : row 110 = true := by decide
private theorem row_111 : row 111 = true := by decide
private theorem row_112 : row 112 = true := by decide
private theorem row_113 : row 113 = true := by decide
private theorem row_114 : row 114 = true := by decide
private theorem row_115 : row 115 = true := by decide
private theorem row_116 : row 116 = true := by decide
private theorem row_117 : row 117 = true := by decide
private theorem row_118 : row 118 = true := by decide
private theorem row_119 : row 119 = true := by decide
private theorem row_120 : row 120 = true := by decide
private theorem row_121 : row 121 = true := by decide
private theorem row_122 : row 122 = true := by decide
private theorem row_123 : row 123 = true := by decide
private theorem row_124 : row 124 = true := by decide
private theorem row_125 : row 125 = true := by decide
private theorem row_126 : row 126 = true := by decide
private theorem row_127 : row 127 = true := by decide
private theorem row_128 : row 128 = true := by decide
private theorem row_129 : row 129 = true := by decide
private theorem row_130 : row 130 = true := by decide
private theorem row_131 : row 131 = true := by decide
private theorem row_132 : row 132 = true := by decide
private theorem row_133 : row 133 = true := by decide
private theorem row_134 : row 134 = true := by decide
private theorem row_135 : row 135 = true := by decide
private theorem row_136 : row 136 = true := by decide
private theorem row_137 : row 137 = true := by decide
private theorem row_138 : row 138 = true := by decide
private theorem row_139 : row 139 = true := by decide
private theorem row_140 : row 140 = true := by decide
private theorem row_141 : row 141 = true := by decide
private theorem row_142 : row 142 = true := by decide
private theorem row_143 : row 143 = true := by decide

private theorem first_0 (z : Nat) (hz : z < 0) : row z = true := by omega
private theorem first_1 (z : Nat) (hz : z < 1) : row z = true := by
  by_cases he : z = 0
  · subst z
    exact row_0
  · exact first_0 z (by omega)
private theorem first_2 (z : Nat) (hz : z < 2) : row z = true := by
  by_cases he : z = 1
  · subst z
    exact row_1
  · exact first_1 z (by omega)
private theorem first_3 (z : Nat) (hz : z < 3) : row z = true := by
  by_cases he : z = 2
  · subst z
    exact row_2
  · exact first_2 z (by omega)
private theorem first_4 (z : Nat) (hz : z < 4) : row z = true := by
  by_cases he : z = 3
  · subst z
    exact row_3
  · exact first_3 z (by omega)
private theorem first_5 (z : Nat) (hz : z < 5) : row z = true := by
  by_cases he : z = 4
  · subst z
    exact row_4
  · exact first_4 z (by omega)
private theorem first_6 (z : Nat) (hz : z < 6) : row z = true := by
  by_cases he : z = 5
  · subst z
    exact row_5
  · exact first_5 z (by omega)
private theorem first_7 (z : Nat) (hz : z < 7) : row z = true := by
  by_cases he : z = 6
  · subst z
    exact row_6
  · exact first_6 z (by omega)
private theorem first_8 (z : Nat) (hz : z < 8) : row z = true := by
  by_cases he : z = 7
  · subst z
    exact row_7
  · exact first_7 z (by omega)
private theorem first_9 (z : Nat) (hz : z < 9) : row z = true := by
  by_cases he : z = 8
  · subst z
    exact row_8
  · exact first_8 z (by omega)
private theorem first_10 (z : Nat) (hz : z < 10) : row z = true := by
  by_cases he : z = 9
  · subst z
    exact row_9
  · exact first_9 z (by omega)
private theorem first_11 (z : Nat) (hz : z < 11) : row z = true := by
  by_cases he : z = 10
  · subst z
    exact row_10
  · exact first_10 z (by omega)
private theorem first_12 (z : Nat) (hz : z < 12) : row z = true := by
  by_cases he : z = 11
  · subst z
    exact row_11
  · exact first_11 z (by omega)
private theorem first_13 (z : Nat) (hz : z < 13) : row z = true := by
  by_cases he : z = 12
  · subst z
    exact row_12
  · exact first_12 z (by omega)
private theorem first_14 (z : Nat) (hz : z < 14) : row z = true := by
  by_cases he : z = 13
  · subst z
    exact row_13
  · exact first_13 z (by omega)
private theorem first_15 (z : Nat) (hz : z < 15) : row z = true := by
  by_cases he : z = 14
  · subst z
    exact row_14
  · exact first_14 z (by omega)
private theorem first_16 (z : Nat) (hz : z < 16) : row z = true := by
  by_cases he : z = 15
  · subst z
    exact row_15
  · exact first_15 z (by omega)
private theorem first_17 (z : Nat) (hz : z < 17) : row z = true := by
  by_cases he : z = 16
  · subst z
    exact row_16
  · exact first_16 z (by omega)
private theorem first_18 (z : Nat) (hz : z < 18) : row z = true := by
  by_cases he : z = 17
  · subst z
    exact row_17
  · exact first_17 z (by omega)
private theorem first_19 (z : Nat) (hz : z < 19) : row z = true := by
  by_cases he : z = 18
  · subst z
    exact row_18
  · exact first_18 z (by omega)
private theorem first_20 (z : Nat) (hz : z < 20) : row z = true := by
  by_cases he : z = 19
  · subst z
    exact row_19
  · exact first_19 z (by omega)
private theorem first_21 (z : Nat) (hz : z < 21) : row z = true := by
  by_cases he : z = 20
  · subst z
    exact row_20
  · exact first_20 z (by omega)
private theorem first_22 (z : Nat) (hz : z < 22) : row z = true := by
  by_cases he : z = 21
  · subst z
    exact row_21
  · exact first_21 z (by omega)
private theorem first_23 (z : Nat) (hz : z < 23) : row z = true := by
  by_cases he : z = 22
  · subst z
    exact row_22
  · exact first_22 z (by omega)
private theorem first_24 (z : Nat) (hz : z < 24) : row z = true := by
  by_cases he : z = 23
  · subst z
    exact row_23
  · exact first_23 z (by omega)
private theorem first_25 (z : Nat) (hz : z < 25) : row z = true := by
  by_cases he : z = 24
  · subst z
    exact row_24
  · exact first_24 z (by omega)
private theorem first_26 (z : Nat) (hz : z < 26) : row z = true := by
  by_cases he : z = 25
  · subst z
    exact row_25
  · exact first_25 z (by omega)
private theorem first_27 (z : Nat) (hz : z < 27) : row z = true := by
  by_cases he : z = 26
  · subst z
    exact row_26
  · exact first_26 z (by omega)
private theorem first_28 (z : Nat) (hz : z < 28) : row z = true := by
  by_cases he : z = 27
  · subst z
    exact row_27
  · exact first_27 z (by omega)
private theorem first_29 (z : Nat) (hz : z < 29) : row z = true := by
  by_cases he : z = 28
  · subst z
    exact row_28
  · exact first_28 z (by omega)
private theorem first_30 (z : Nat) (hz : z < 30) : row z = true := by
  by_cases he : z = 29
  · subst z
    exact row_29
  · exact first_29 z (by omega)
private theorem first_31 (z : Nat) (hz : z < 31) : row z = true := by
  by_cases he : z = 30
  · subst z
    exact row_30
  · exact first_30 z (by omega)
private theorem first_32 (z : Nat) (hz : z < 32) : row z = true := by
  by_cases he : z = 31
  · subst z
    exact row_31
  · exact first_31 z (by omega)
private theorem first_33 (z : Nat) (hz : z < 33) : row z = true := by
  by_cases he : z = 32
  · subst z
    exact row_32
  · exact first_32 z (by omega)
private theorem first_34 (z : Nat) (hz : z < 34) : row z = true := by
  by_cases he : z = 33
  · subst z
    exact row_33
  · exact first_33 z (by omega)
private theorem first_35 (z : Nat) (hz : z < 35) : row z = true := by
  by_cases he : z = 34
  · subst z
    exact row_34
  · exact first_34 z (by omega)
private theorem first_36 (z : Nat) (hz : z < 36) : row z = true := by
  by_cases he : z = 35
  · subst z
    exact row_35
  · exact first_35 z (by omega)
private theorem first_37 (z : Nat) (hz : z < 37) : row z = true := by
  by_cases he : z = 36
  · subst z
    exact row_36
  · exact first_36 z (by omega)
private theorem first_38 (z : Nat) (hz : z < 38) : row z = true := by
  by_cases he : z = 37
  · subst z
    exact row_37
  · exact first_37 z (by omega)
private theorem first_39 (z : Nat) (hz : z < 39) : row z = true := by
  by_cases he : z = 38
  · subst z
    exact row_38
  · exact first_38 z (by omega)
private theorem first_40 (z : Nat) (hz : z < 40) : row z = true := by
  by_cases he : z = 39
  · subst z
    exact row_39
  · exact first_39 z (by omega)
private theorem first_41 (z : Nat) (hz : z < 41) : row z = true := by
  by_cases he : z = 40
  · subst z
    exact row_40
  · exact first_40 z (by omega)
private theorem first_42 (z : Nat) (hz : z < 42) : row z = true := by
  by_cases he : z = 41
  · subst z
    exact row_41
  · exact first_41 z (by omega)
private theorem first_43 (z : Nat) (hz : z < 43) : row z = true := by
  by_cases he : z = 42
  · subst z
    exact row_42
  · exact first_42 z (by omega)
private theorem first_44 (z : Nat) (hz : z < 44) : row z = true := by
  by_cases he : z = 43
  · subst z
    exact row_43
  · exact first_43 z (by omega)
private theorem first_45 (z : Nat) (hz : z < 45) : row z = true := by
  by_cases he : z = 44
  · subst z
    exact row_44
  · exact first_44 z (by omega)
private theorem first_46 (z : Nat) (hz : z < 46) : row z = true := by
  by_cases he : z = 45
  · subst z
    exact row_45
  · exact first_45 z (by omega)
private theorem first_47 (z : Nat) (hz : z < 47) : row z = true := by
  by_cases he : z = 46
  · subst z
    exact row_46
  · exact first_46 z (by omega)
private theorem first_48 (z : Nat) (hz : z < 48) : row z = true := by
  by_cases he : z = 47
  · subst z
    exact row_47
  · exact first_47 z (by omega)
private theorem first_49 (z : Nat) (hz : z < 49) : row z = true := by
  by_cases he : z = 48
  · subst z
    exact row_48
  · exact first_48 z (by omega)
private theorem first_50 (z : Nat) (hz : z < 50) : row z = true := by
  by_cases he : z = 49
  · subst z
    exact row_49
  · exact first_49 z (by omega)
private theorem first_51 (z : Nat) (hz : z < 51) : row z = true := by
  by_cases he : z = 50
  · subst z
    exact row_50
  · exact first_50 z (by omega)
private theorem first_52 (z : Nat) (hz : z < 52) : row z = true := by
  by_cases he : z = 51
  · subst z
    exact row_51
  · exact first_51 z (by omega)
private theorem first_53 (z : Nat) (hz : z < 53) : row z = true := by
  by_cases he : z = 52
  · subst z
    exact row_52
  · exact first_52 z (by omega)
private theorem first_54 (z : Nat) (hz : z < 54) : row z = true := by
  by_cases he : z = 53
  · subst z
    exact row_53
  · exact first_53 z (by omega)
private theorem first_55 (z : Nat) (hz : z < 55) : row z = true := by
  by_cases he : z = 54
  · subst z
    exact row_54
  · exact first_54 z (by omega)
private theorem first_56 (z : Nat) (hz : z < 56) : row z = true := by
  by_cases he : z = 55
  · subst z
    exact row_55
  · exact first_55 z (by omega)
private theorem first_57 (z : Nat) (hz : z < 57) : row z = true := by
  by_cases he : z = 56
  · subst z
    exact row_56
  · exact first_56 z (by omega)
private theorem first_58 (z : Nat) (hz : z < 58) : row z = true := by
  by_cases he : z = 57
  · subst z
    exact row_57
  · exact first_57 z (by omega)
private theorem first_59 (z : Nat) (hz : z < 59) : row z = true := by
  by_cases he : z = 58
  · subst z
    exact row_58
  · exact first_58 z (by omega)
private theorem first_60 (z : Nat) (hz : z < 60) : row z = true := by
  by_cases he : z = 59
  · subst z
    exact row_59
  · exact first_59 z (by omega)
private theorem first_61 (z : Nat) (hz : z < 61) : row z = true := by
  by_cases he : z = 60
  · subst z
    exact row_60
  · exact first_60 z (by omega)
private theorem first_62 (z : Nat) (hz : z < 62) : row z = true := by
  by_cases he : z = 61
  · subst z
    exact row_61
  · exact first_61 z (by omega)
private theorem first_63 (z : Nat) (hz : z < 63) : row z = true := by
  by_cases he : z = 62
  · subst z
    exact row_62
  · exact first_62 z (by omega)
private theorem first_64 (z : Nat) (hz : z < 64) : row z = true := by
  by_cases he : z = 63
  · subst z
    exact row_63
  · exact first_63 z (by omega)
private theorem first_65 (z : Nat) (hz : z < 65) : row z = true := by
  by_cases he : z = 64
  · subst z
    exact row_64
  · exact first_64 z (by omega)
private theorem first_66 (z : Nat) (hz : z < 66) : row z = true := by
  by_cases he : z = 65
  · subst z
    exact row_65
  · exact first_65 z (by omega)
private theorem first_67 (z : Nat) (hz : z < 67) : row z = true := by
  by_cases he : z = 66
  · subst z
    exact row_66
  · exact first_66 z (by omega)
private theorem first_68 (z : Nat) (hz : z < 68) : row z = true := by
  by_cases he : z = 67
  · subst z
    exact row_67
  · exact first_67 z (by omega)
private theorem first_69 (z : Nat) (hz : z < 69) : row z = true := by
  by_cases he : z = 68
  · subst z
    exact row_68
  · exact first_68 z (by omega)
private theorem first_70 (z : Nat) (hz : z < 70) : row z = true := by
  by_cases he : z = 69
  · subst z
    exact row_69
  · exact first_69 z (by omega)
private theorem first_71 (z : Nat) (hz : z < 71) : row z = true := by
  by_cases he : z = 70
  · subst z
    exact row_70
  · exact first_70 z (by omega)
private theorem first_72 (z : Nat) (hz : z < 72) : row z = true := by
  by_cases he : z = 71
  · subst z
    exact row_71
  · exact first_71 z (by omega)
private theorem first_73 (z : Nat) (hz : z < 73) : row z = true := by
  by_cases he : z = 72
  · subst z
    exact row_72
  · exact first_72 z (by omega)
private theorem first_74 (z : Nat) (hz : z < 74) : row z = true := by
  by_cases he : z = 73
  · subst z
    exact row_73
  · exact first_73 z (by omega)
private theorem first_75 (z : Nat) (hz : z < 75) : row z = true := by
  by_cases he : z = 74
  · subst z
    exact row_74
  · exact first_74 z (by omega)
private theorem first_76 (z : Nat) (hz : z < 76) : row z = true := by
  by_cases he : z = 75
  · subst z
    exact row_75
  · exact first_75 z (by omega)
private theorem first_77 (z : Nat) (hz : z < 77) : row z = true := by
  by_cases he : z = 76
  · subst z
    exact row_76
  · exact first_76 z (by omega)
private theorem first_78 (z : Nat) (hz : z < 78) : row z = true := by
  by_cases he : z = 77
  · subst z
    exact row_77
  · exact first_77 z (by omega)
private theorem first_79 (z : Nat) (hz : z < 79) : row z = true := by
  by_cases he : z = 78
  · subst z
    exact row_78
  · exact first_78 z (by omega)
private theorem first_80 (z : Nat) (hz : z < 80) : row z = true := by
  by_cases he : z = 79
  · subst z
    exact row_79
  · exact first_79 z (by omega)
private theorem first_81 (z : Nat) (hz : z < 81) : row z = true := by
  by_cases he : z = 80
  · subst z
    exact row_80
  · exact first_80 z (by omega)
private theorem first_82 (z : Nat) (hz : z < 82) : row z = true := by
  by_cases he : z = 81
  · subst z
    exact row_81
  · exact first_81 z (by omega)
private theorem first_83 (z : Nat) (hz : z < 83) : row z = true := by
  by_cases he : z = 82
  · subst z
    exact row_82
  · exact first_82 z (by omega)
private theorem first_84 (z : Nat) (hz : z < 84) : row z = true := by
  by_cases he : z = 83
  · subst z
    exact row_83
  · exact first_83 z (by omega)
private theorem first_85 (z : Nat) (hz : z < 85) : row z = true := by
  by_cases he : z = 84
  · subst z
    exact row_84
  · exact first_84 z (by omega)
private theorem first_86 (z : Nat) (hz : z < 86) : row z = true := by
  by_cases he : z = 85
  · subst z
    exact row_85
  · exact first_85 z (by omega)
private theorem first_87 (z : Nat) (hz : z < 87) : row z = true := by
  by_cases he : z = 86
  · subst z
    exact row_86
  · exact first_86 z (by omega)
private theorem first_88 (z : Nat) (hz : z < 88) : row z = true := by
  by_cases he : z = 87
  · subst z
    exact row_87
  · exact first_87 z (by omega)
private theorem first_89 (z : Nat) (hz : z < 89) : row z = true := by
  by_cases he : z = 88
  · subst z
    exact row_88
  · exact first_88 z (by omega)
private theorem first_90 (z : Nat) (hz : z < 90) : row z = true := by
  by_cases he : z = 89
  · subst z
    exact row_89
  · exact first_89 z (by omega)
private theorem first_91 (z : Nat) (hz : z < 91) : row z = true := by
  by_cases he : z = 90
  · subst z
    exact row_90
  · exact first_90 z (by omega)
private theorem first_92 (z : Nat) (hz : z < 92) : row z = true := by
  by_cases he : z = 91
  · subst z
    exact row_91
  · exact first_91 z (by omega)
private theorem first_93 (z : Nat) (hz : z < 93) : row z = true := by
  by_cases he : z = 92
  · subst z
    exact row_92
  · exact first_92 z (by omega)
private theorem first_94 (z : Nat) (hz : z < 94) : row z = true := by
  by_cases he : z = 93
  · subst z
    exact row_93
  · exact first_93 z (by omega)
private theorem first_95 (z : Nat) (hz : z < 95) : row z = true := by
  by_cases he : z = 94
  · subst z
    exact row_94
  · exact first_94 z (by omega)
private theorem first_96 (z : Nat) (hz : z < 96) : row z = true := by
  by_cases he : z = 95
  · subst z
    exact row_95
  · exact first_95 z (by omega)
private theorem first_97 (z : Nat) (hz : z < 97) : row z = true := by
  by_cases he : z = 96
  · subst z
    exact row_96
  · exact first_96 z (by omega)
private theorem first_98 (z : Nat) (hz : z < 98) : row z = true := by
  by_cases he : z = 97
  · subst z
    exact row_97
  · exact first_97 z (by omega)
private theorem first_99 (z : Nat) (hz : z < 99) : row z = true := by
  by_cases he : z = 98
  · subst z
    exact row_98
  · exact first_98 z (by omega)
private theorem first_100 (z : Nat) (hz : z < 100) : row z = true := by
  by_cases he : z = 99
  · subst z
    exact row_99
  · exact first_99 z (by omega)
private theorem first_101 (z : Nat) (hz : z < 101) : row z = true := by
  by_cases he : z = 100
  · subst z
    exact row_100
  · exact first_100 z (by omega)
private theorem first_102 (z : Nat) (hz : z < 102) : row z = true := by
  by_cases he : z = 101
  · subst z
    exact row_101
  · exact first_101 z (by omega)
private theorem first_103 (z : Nat) (hz : z < 103) : row z = true := by
  by_cases he : z = 102
  · subst z
    exact row_102
  · exact first_102 z (by omega)
private theorem first_104 (z : Nat) (hz : z < 104) : row z = true := by
  by_cases he : z = 103
  · subst z
    exact row_103
  · exact first_103 z (by omega)
private theorem first_105 (z : Nat) (hz : z < 105) : row z = true := by
  by_cases he : z = 104
  · subst z
    exact row_104
  · exact first_104 z (by omega)
private theorem first_106 (z : Nat) (hz : z < 106) : row z = true := by
  by_cases he : z = 105
  · subst z
    exact row_105
  · exact first_105 z (by omega)
private theorem first_107 (z : Nat) (hz : z < 107) : row z = true := by
  by_cases he : z = 106
  · subst z
    exact row_106
  · exact first_106 z (by omega)
private theorem first_108 (z : Nat) (hz : z < 108) : row z = true := by
  by_cases he : z = 107
  · subst z
    exact row_107
  · exact first_107 z (by omega)
private theorem first_109 (z : Nat) (hz : z < 109) : row z = true := by
  by_cases he : z = 108
  · subst z
    exact row_108
  · exact first_108 z (by omega)
private theorem first_110 (z : Nat) (hz : z < 110) : row z = true := by
  by_cases he : z = 109
  · subst z
    exact row_109
  · exact first_109 z (by omega)
private theorem first_111 (z : Nat) (hz : z < 111) : row z = true := by
  by_cases he : z = 110
  · subst z
    exact row_110
  · exact first_110 z (by omega)
private theorem first_112 (z : Nat) (hz : z < 112) : row z = true := by
  by_cases he : z = 111
  · subst z
    exact row_111
  · exact first_111 z (by omega)
private theorem first_113 (z : Nat) (hz : z < 113) : row z = true := by
  by_cases he : z = 112
  · subst z
    exact row_112
  · exact first_112 z (by omega)
private theorem first_114 (z : Nat) (hz : z < 114) : row z = true := by
  by_cases he : z = 113
  · subst z
    exact row_113
  · exact first_113 z (by omega)
private theorem first_115 (z : Nat) (hz : z < 115) : row z = true := by
  by_cases he : z = 114
  · subst z
    exact row_114
  · exact first_114 z (by omega)
private theorem first_116 (z : Nat) (hz : z < 116) : row z = true := by
  by_cases he : z = 115
  · subst z
    exact row_115
  · exact first_115 z (by omega)
private theorem first_117 (z : Nat) (hz : z < 117) : row z = true := by
  by_cases he : z = 116
  · subst z
    exact row_116
  · exact first_116 z (by omega)
private theorem first_118 (z : Nat) (hz : z < 118) : row z = true := by
  by_cases he : z = 117
  · subst z
    exact row_117
  · exact first_117 z (by omega)
private theorem first_119 (z : Nat) (hz : z < 119) : row z = true := by
  by_cases he : z = 118
  · subst z
    exact row_118
  · exact first_118 z (by omega)
private theorem first_120 (z : Nat) (hz : z < 120) : row z = true := by
  by_cases he : z = 119
  · subst z
    exact row_119
  · exact first_119 z (by omega)
private theorem first_121 (z : Nat) (hz : z < 121) : row z = true := by
  by_cases he : z = 120
  · subst z
    exact row_120
  · exact first_120 z (by omega)
private theorem first_122 (z : Nat) (hz : z < 122) : row z = true := by
  by_cases he : z = 121
  · subst z
    exact row_121
  · exact first_121 z (by omega)
private theorem first_123 (z : Nat) (hz : z < 123) : row z = true := by
  by_cases he : z = 122
  · subst z
    exact row_122
  · exact first_122 z (by omega)
private theorem first_124 (z : Nat) (hz : z < 124) : row z = true := by
  by_cases he : z = 123
  · subst z
    exact row_123
  · exact first_123 z (by omega)
private theorem first_125 (z : Nat) (hz : z < 125) : row z = true := by
  by_cases he : z = 124
  · subst z
    exact row_124
  · exact first_124 z (by omega)
private theorem first_126 (z : Nat) (hz : z < 126) : row z = true := by
  by_cases he : z = 125
  · subst z
    exact row_125
  · exact first_125 z (by omega)
private theorem first_127 (z : Nat) (hz : z < 127) : row z = true := by
  by_cases he : z = 126
  · subst z
    exact row_126
  · exact first_126 z (by omega)
private theorem first_128 (z : Nat) (hz : z < 128) : row z = true := by
  by_cases he : z = 127
  · subst z
    exact row_127
  · exact first_127 z (by omega)
private theorem first_129 (z : Nat) (hz : z < 129) : row z = true := by
  by_cases he : z = 128
  · subst z
    exact row_128
  · exact first_128 z (by omega)
private theorem first_130 (z : Nat) (hz : z < 130) : row z = true := by
  by_cases he : z = 129
  · subst z
    exact row_129
  · exact first_129 z (by omega)
private theorem first_131 (z : Nat) (hz : z < 131) : row z = true := by
  by_cases he : z = 130
  · subst z
    exact row_130
  · exact first_130 z (by omega)
private theorem first_132 (z : Nat) (hz : z < 132) : row z = true := by
  by_cases he : z = 131
  · subst z
    exact row_131
  · exact first_131 z (by omega)
private theorem first_133 (z : Nat) (hz : z < 133) : row z = true := by
  by_cases he : z = 132
  · subst z
    exact row_132
  · exact first_132 z (by omega)
private theorem first_134 (z : Nat) (hz : z < 134) : row z = true := by
  by_cases he : z = 133
  · subst z
    exact row_133
  · exact first_133 z (by omega)
private theorem first_135 (z : Nat) (hz : z < 135) : row z = true := by
  by_cases he : z = 134
  · subst z
    exact row_134
  · exact first_134 z (by omega)
private theorem first_136 (z : Nat) (hz : z < 136) : row z = true := by
  by_cases he : z = 135
  · subst z
    exact row_135
  · exact first_135 z (by omega)
private theorem first_137 (z : Nat) (hz : z < 137) : row z = true := by
  by_cases he : z = 136
  · subst z
    exact row_136
  · exact first_136 z (by omega)
private theorem first_138 (z : Nat) (hz : z < 138) : row z = true := by
  by_cases he : z = 137
  · subst z
    exact row_137
  · exact first_137 z (by omega)
private theorem first_139 (z : Nat) (hz : z < 139) : row z = true := by
  by_cases he : z = 138
  · subst z
    exact row_138
  · exact first_138 z (by omega)
private theorem first_140 (z : Nat) (hz : z < 140) : row z = true := by
  by_cases he : z = 139
  · subst z
    exact row_139
  · exact first_139 z (by omega)
private theorem first_141 (z : Nat) (hz : z < 141) : row z = true := by
  by_cases he : z = 140
  · subst z
    exact row_140
  · exact first_140 z (by omega)
private theorem first_142 (z : Nat) (hz : z < 142) : row z = true := by
  by_cases he : z = 141
  · subst z
    exact row_141
  · exact first_141 z (by omega)
private theorem first_143 (z : Nat) (hz : z < 143) : row z = true := by
  by_cases he : z = 142
  · subst z
    exact row_142
  · exact first_142 z (by omega)
private theorem first_144 (z : Nat) (hz : z < 144) : row z = true := by
  by_cases he : z = 143
  · subst z
    exact row_143
  · exact first_143 z (by omega)

private theorem mergeBound (z t i j : Nat) (hz : z < 144) (ht : t < 81)
    (hlegal : (branch z t).legal = true) (hk : (branch z t).highs + i + j < 14) :
    lower z ((branch z t).highs+i+j) ≤
      (branch z t).lows + lower (branch z t).left i + lower (branch z t).right j := by
  have allRows : row z = true := first_144 z hz
  change (List.range 81).all _ = true at allRows
  have test := List.all_eq_true.mp allRows t (List.mem_range.mpr ht)
  simp only [hlegal, if_true] at test
  have hi : i < 14 := by omega
  have hj : j < 14 := by omega
  have ti := List.all_eq_true.mp test i (List.mem_range.mpr hi)
  have tj := List.all_eq_true.mp ti j (List.mem_range.mpr hj)
  simpa [clause, hk] using tj

inductive Realized : Nat → Nat → Nat → Prop where
  | base (z : Nat) (hz : z = 0 ∨ z = 1 ∨ z = 4 ∨ z = 5) : Realized z 0 0
  | node (z t i j p q : Nat) (hz : z < 144) (ht : t < 81)
      (legal : (branch z t).legal = true)
      (leftTree : Realized (branch z t).left i p)
      (rightTree : Realized (branch z t).right j q) :
      Realized z ((branch z t).highs+i+j) ((branch z t).lows+p+q)

theorem lower_bound {z f p : Nat} (shape : Realized z f p) (hf : f < 14) :
    lower z f ≤ p := by
  induction shape with
  | base z hz => rcases hz with rfl | rfl | rfl | rfl <;> decide
  | node z t i j p q hz ht hv leftTree rightTree ihl ihr =>
    have a := mergeBound z t i j hz ht hv hf
    have b := ihl (by omega)
    have c := ihr (by omega)
    omega

theorem boundary_ge_high {f p : Nat} (shape : Realized 0 f p) (hf : f ≤ 12) :
    f ≤ p := by
  have lowerCheck : (List.range 13).all (fun k => decide (k ≤ lower 0 k)) = true := by decide
  have hl := List.all_eq_true.mp lowerCheck f (List.mem_range.mpr (by omega))
  have h₁ : f ≤ lower 0 f := by simpa using hl
  exact Nat.le_trans h₁ (lower_bound shape (by omega))

theorem small_boundary_surplus {f p : Nat} (shape : Realized 0 f p)
    (positive : 0 < f) (small : f ≤ 5) : f < p := by
  have check : (List.range 6).all (fun k => decide (k = 0 ∨ k < lower 0 k)) = true := by decide
  have hl := List.all_eq_true.mp check f (List.mem_range.mpr (by omega))
  have hn : f ≠ 0 := by omega
  have h₁ : f < lower 0 f := by simpa [hn] using hl
  exact Nat.lt_of_lt_of_le h₁ (lower_bound shape (by omega))

theorem shortlex_signed_count (prefixCount rotation endingTranslation endingRotation extra : Nat)
    (hT : endingTranslation ≤ prefixCount)
    (hR : endingRotation ≤ 2*rotation)
    (hDel : endingRotation + rotation ≤ prefixCount + extra) :
    3*(endingTranslation + endingRotation) ≤ 5*prefixCount+2*extra := by omega

end CayleyGrowth.TerminalContour

#print axioms CayleyGrowth.TerminalContour.lower_bound
#print axioms CayleyGrowth.TerminalContour.boundary_ge_high
#print axioms CayleyGrowth.TerminalContour.small_boundary_surplus
#print axioms CayleyGrowth.TerminalContour.shortlex_signed_count
