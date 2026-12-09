prelude
import Init.Data.Array.Basic
import Init.Tactics

namespace Erdos132.FourPinColors

inductive Hue where
  | z | s | t

structure Word where
  c01 : Hue
  c02 : Hue
  c03 : Hue
  c12 : Hue
  c13 : Hue
  c23 : Hue

private def same : Hue → Hue → Bool
  | .z, .z | .s, .s | .t, .t => true
  | _, _ => false

def hasHue (w : Word) (h : Hue) : Bool :=
  same w.c01 h || same w.c02 h || same w.c03 h || same w.c12 h || same w.c13 h || same w.c23 h

/-- Each branch pulls back an edge coloring along the indicated site permutation. -/
def permute (index : Nat) (w : Word) : Word :=
  match index with
  | 0 => ⟨w.c01, w.c02, w.c03, w.c12, w.c13, w.c23⟩ -- 0123
  | 1 => ⟨w.c01, w.c03, w.c02, w.c13, w.c12, w.c23⟩ -- 0132
  | 2 => ⟨w.c02, w.c01, w.c03, w.c12, w.c23, w.c13⟩ -- 0213
  | 3 => ⟨w.c02, w.c03, w.c01, w.c23, w.c12, w.c13⟩ -- 0231
  | 4 => ⟨w.c03, w.c01, w.c02, w.c13, w.c23, w.c12⟩ -- 0312
  | 5 => ⟨w.c03, w.c02, w.c01, w.c23, w.c13, w.c12⟩ -- 0321
  | 6 => ⟨w.c01, w.c12, w.c13, w.c02, w.c03, w.c23⟩ -- 1023
  | 7 => ⟨w.c01, w.c13, w.c12, w.c03, w.c02, w.c23⟩ -- 1032
  | 8 => ⟨w.c12, w.c01, w.c13, w.c02, w.c23, w.c03⟩ -- 1203
  | 9 => ⟨w.c12, w.c13, w.c01, w.c23, w.c02, w.c03⟩ -- 1230
  | 10 => ⟨w.c13, w.c01, w.c12, w.c03, w.c23, w.c02⟩ -- 1302
  | 11 => ⟨w.c13, w.c12, w.c01, w.c23, w.c03, w.c02⟩ -- 1320
  | 12 => ⟨w.c02, w.c12, w.c23, w.c01, w.c03, w.c13⟩ -- 2013
  | 13 => ⟨w.c02, w.c23, w.c12, w.c03, w.c01, w.c13⟩ -- 2031
  | 14 => ⟨w.c12, w.c02, w.c23, w.c01, w.c13, w.c03⟩ -- 2103
  | 15 => ⟨w.c12, w.c23, w.c02, w.c13, w.c01, w.c03⟩ -- 2130
  | 16 => ⟨w.c23, w.c02, w.c12, w.c03, w.c13, w.c01⟩ -- 2301
  | 17 => ⟨w.c23, w.c12, w.c02, w.c13, w.c03, w.c01⟩ -- 2310
  | 18 => ⟨w.c03, w.c13, w.c23, w.c01, w.c02, w.c12⟩ -- 3012
  | 19 => ⟨w.c03, w.c23, w.c13, w.c02, w.c01, w.c12⟩ -- 3021
  | 20 => ⟨w.c13, w.c03, w.c23, w.c01, w.c12, w.c02⟩ -- 3102
  | 21 => ⟨w.c13, w.c23, w.c03, w.c12, w.c01, w.c02⟩ -- 3120
  | 22 => ⟨w.c23, w.c03, w.c13, w.c02, w.c12, w.c01⟩ -- 3201
  | _ => ⟨w.c23, w.c13, w.c03, w.c12, w.c02, w.c01⟩ -- 3210

def rename (index : Nat) (h : Hue) : Hue :=
  match index, h with
  | 0, .z => .z
  | 0, .s => .s
  | 0, .t => .t
  | 1, .z => .z
  | 1, .s => .t
  | 1, .t => .s
  | 2, .z => .s
  | 2, .s => .z
  | 2, .t => .t
  | 3, .z => .s
  | 3, .s => .t
  | 3, .t => .z
  | 4, .z => .t
  | 4, .s => .z
  | 4, .t => .s
  | _, .z => .t
  | _, .s => .s
  | _, .t => .z

def renameAll (index : Nat) (w : Word) : Word :=
  ⟨rename index w.c01, rename index w.c02, rename index w.c03, rename index w.c12, rename index w.c13, rename index w.c23⟩

def representative : Word → Bool
  | ⟨.z, .z, .z, .z, .s, .t⟩ => true
  | ⟨.z, .z, .z, .s, .s, .t⟩ => true
  | ⟨.z, .z, .s, .z, .s, .t⟩ => true
  | ⟨.z, .z, .s, .s, .z, .t⟩ => true
  | ⟨.z, .z, .s, .s, .s, .t⟩ => true
  | ⟨.z, .z, .s, .t, .s, .t⟩ => true
  | ⟨.z, .z, .s, .s, .t, .t⟩ => true
  | ⟨.z, .z, .s, .t, .z, .z⟩ => true
  | ⟨.z, .s, .t, .t, .s, .z⟩ => true
  | _ => false

private def code : Hue → Nat
  | .z => 0
  | .s => 1
  | .t => 2

/-- A conveniently short certificate chooses a vertex permutation and a hue permutation.
The theorem below evaluates and checks every such choice in the kernel. -/
def ticket (w : Word) : Nat :=
  let i := (3 * (3*(3*code w.c03 + code w.c12) + code w.c13) + code w.c23)
  let a : List Nat := match w.c01,w.c02 with
    | .z, .z => 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 6 :: 0 :: 0 :: 0 :: 18 :: 12 :: 25 :: 0 :: 7 :: 0 :: 19 :: 24 :: 13 :: 0 :: 1 :: 0 :: 0 :: 0 :: 36 :: 0 :: 0 :: 0 :: 72 :: 12 :: 49 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 12 :: 12 :: 0 :: 0 :: 116 :: 93 :: 110 :: 110 :: 0 :: 57 :: 12 :: 57 :: 0 :: 37 :: 0 :: 73 :: 48 :: 13 :: 0 :: 1 :: 0 :: 1 :: 92 :: 117 :: 56 :: 56 :: 13 :: 111 :: 1 :: 111 :: 0 :: 1 :: 0 :: 13 :: 1 :: 13 :: 0 :: 1 :: 0 :: []
    | .z, .s => 0 :: 0 :: 42 :: 0 :: 0 :: 6 :: 6 :: 80 :: 129 :: 0 :: 0 :: 6 :: 0 :: 0 :: 6 :: 74 :: 74 :: 6 :: 108 :: 24 :: 61 :: 24 :: 24 :: 6 :: 69 :: 24 :: 69 :: 0 :: 0 :: 36 :: 0 :: 0 :: 36 :: 20 :: 20 :: 20 :: 0 :: 0 :: 42 :: 0 :: 0 :: 20 :: 20 :: 80 :: 143 :: 32 :: 32 :: 32 :: 32 :: 116 :: 107 :: 20 :: 100 :: 107 :: 54 :: 48 :: 61 :: 48 :: 48 :: 36 :: 123 :: 37 :: 123 :: 86 :: 86 :: 42 :: 56 :: 92 :: 137 :: 74 :: 100 :: 137 :: 61 :: 43 :: 61 :: 0 :: 100 :: 107 :: 69 :: 100 :: 129 :: []
    | .z, .t => 0 :: 43 :: 0 :: 7 :: 128 :: 81 :: 0 :: 7 :: 0 :: 109 :: 60 :: 25 :: 68 :: 68 :: 25 :: 25 :: 7 :: 25 :: 0 :: 7 :: 0 :: 75 :: 7 :: 75 :: 0 :: 7 :: 0 :: 55 :: 60 :: 49 :: 122 :: 122 :: 36 :: 49 :: 37 :: 49 :: 60 :: 60 :: 42 :: 68 :: 128 :: 101 :: 1 :: 106 :: 101 :: 87 :: 43 :: 87 :: 75 :: 136 :: 101 :: 57 :: 136 :: 93 :: 0 :: 37 :: 0 :: 21 :: 21 :: 21 :: 0 :: 37 :: 0 :: 33 :: 33 :: 33 :: 21 :: 106 :: 101 :: 33 :: 106 :: 117 :: 0 :: 43 :: 0 :: 21 :: 142 :: 81 :: 0 :: 21 :: 0 :: []
    | .s, .z => 0 :: 0 :: 18 :: 0 :: 0 :: 44 :: 78 :: 18 :: 141 :: 0 :: 0 :: 38 :: 0 :: 0 :: 38 :: 18 :: 18 :: 18 :: 114 :: 30 :: 105 :: 30 :: 30 :: 30 :: 97 :: 18 :: 105 :: 0 :: 0 :: 8 :: 0 :: 0 :: 8 :: 72 :: 72 :: 8 :: 0 :: 0 :: 8 :: 0 :: 0 :: 44 :: 78 :: 8 :: 131 :: 26 :: 26 :: 8 :: 26 :: 110 :: 64 :: 26 :: 71 :: 71 :: 90 :: 54 :: 135 :: 84 :: 84 :: 44 :: 97 :: 72 :: 135 :: 50 :: 50 :: 38 :: 50 :: 56 :: 64 :: 40 :: 125 :: 125 :: 97 :: 2 :: 105 :: 46 :: 64 :: 64 :: 97 :: 71 :: 131 :: []
    | .s, .s => 0 :: 0 :: 2 :: 0 :: 0 :: 2 :: 14 :: 14 :: 2 :: 0 :: 0 :: 2 :: 0 :: 0 :: 38 :: 14 :: 74 :: 52 :: 108 :: 108 :: 2 :: 114 :: 2 :: 95 :: 14 :: 59 :: 59 :: 0 :: 0 :: 2 :: 0 :: 0 :: 8 :: 14 :: 20 :: 28 :: 0 :: 0 :: 2 :: 0 :: 0 :: 0 :: 4 :: 0 :: 0 :: 26 :: 22 :: 16 :: 10 :: 0 :: 0 :: 4 :: 0 :: 0 :: 54 :: 54 :: 16 :: 90 :: 4 :: 119 :: 4 :: 113 :: 113 :: 50 :: 76 :: 16 :: 40 :: 0 :: 0 :: 4 :: 0 :: 0 :: 4 :: 16 :: 16 :: 4 :: 0 :: 0 :: 4 :: 0 :: 0 :: []
    | .s, .t => 126 :: 66 :: 99 :: 62 :: 62 :: 44 :: 103 :: 4 :: 99 :: 120 :: 120 :: 38 :: 62 :: 58 :: 52 :: 40 :: 52 :: 52 :: 133 :: 77 :: 99 :: 46 :: 89 :: 89 :: 133 :: 59 :: 95 :: 66 :: 66 :: 28 :: 62 :: 112 :: 28 :: 10 :: 28 :: 28 :: 126 :: 10 :: 83 :: 46 :: 0 :: 0 :: 10 :: 0 :: 0 :: 10 :: 77 :: 77 :: 10 :: 0 :: 0 :: 10 :: 0 :: 0 :: 103 :: 23 :: 99 :: 35 :: 35 :: 35 :: 103 :: 35 :: 119 :: 23 :: 23 :: 23 :: 40 :: 0 :: 0 :: 40 :: 0 :: 0 :: 139 :: 23 :: 83 :: 46 :: 0 :: 0 :: 23 :: 0 :: 0 :: []
    | .t, .z => 0 :: 19 :: 0 :: 79 :: 140 :: 19 :: 0 :: 45 :: 0 :: 115 :: 104 :: 31 :: 96 :: 104 :: 19 :: 31 :: 31 :: 31 :: 0 :: 39 :: 0 :: 19 :: 19 :: 19 :: 0 :: 39 :: 0 :: 91 :: 134 :: 55 :: 96 :: 134 :: 73 :: 85 :: 45 :: 85 :: 96 :: 104 :: 3 :: 96 :: 130 :: 70 :: 47 :: 65 :: 65 :: 51 :: 39 :: 51 :: 41 :: 124 :: 124 :: 51 :: 65 :: 57 :: 0 :: 9 :: 0 :: 73 :: 9 :: 73 :: 0 :: 9 :: 0 :: 27 :: 9 :: 27 :: 27 :: 70 :: 70 :: 27 :: 65 :: 111 :: 0 :: 9 :: 0 :: 79 :: 130 :: 9 :: 0 :: 45 :: 0 :: []
    | .t, .s => 127 :: 98 :: 67 :: 102 :: 98 :: 5 :: 63 :: 45 :: 63 :: 132 :: 98 :: 76 :: 132 :: 94 :: 58 :: 47 :: 88 :: 88 :: 121 :: 39 :: 121 :: 41 :: 53 :: 53 :: 63 :: 53 :: 59 :: 102 :: 98 :: 22 :: 102 :: 118 :: 34 :: 34 :: 34 :: 34 :: 138 :: 82 :: 22 :: 22 :: 0 :: 0 :: 47 :: 0 :: 0 :: 22 :: 22 :: 22 :: 41 :: 0 :: 0 :: 41 :: 0 :: 0 :: 67 :: 29 :: 67 :: 11 :: 29 :: 29 :: 63 :: 29 :: 113 :: 11 :: 76 :: 76 :: 11 :: 0 :: 0 :: 11 :: 0 :: 0 :: 127 :: 82 :: 11 :: 11 :: 0 :: 0 :: 47 :: 0 :: 0 :: []
    | .t, .t => 0 :: 3 :: 0 :: 15 :: 3 :: 15 :: 0 :: 3 :: 0 :: 109 :: 3 :: 109 :: 15 :: 58 :: 58 :: 115 :: 94 :: 3 :: 0 :: 3 :: 0 :: 15 :: 53 :: 75 :: 0 :: 39 :: 0 :: 55 :: 17 :: 55 :: 5 :: 112 :: 112 :: 91 :: 118 :: 5 :: 5 :: 17 :: 17 :: 5 :: 0 :: 0 :: 5 :: 0 :: 0 :: 51 :: 17 :: 77 :: 5 :: 0 :: 0 :: 41 :: 0 :: 0 :: 0 :: 3 :: 0 :: 15 :: 29 :: 21 :: 0 :: 9 :: 0 :: 27 :: 17 :: 23 :: 5 :: 0 :: 0 :: 11 :: 0 :: 0 :: 0 :: 3 :: 0 :: 5 :: 0 :: 0 :: 0 :: 0 :: 0 :: []
  a[i]?.getD 0

def transport (w : Word) : Word :=
  let n := ticket w
  renameAll (n%6) (permute (n/6) w)

def covered (w : Word) : Bool :=
  !(hasHue w .z && hasHue w .s && hasHue w .t) || representative (transport w)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
private theorem page_zz (c d e f : Hue) : covered ⟨.z, .z, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_zs (c d e f : Hue) : covered ⟨.z, .s, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_zt (c d e f : Hue) : covered ⟨.z, .t, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_sz (c d e f : Hue) : covered ⟨.s, .z, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_ss (c d e f : Hue) : covered ⟨.s, .s, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_st (c d e f : Hue) : covered ⟨.s, .t, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_tz (c d e f : Hue) : covered ⟨.t, .z, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_ts (c d e f : Hue) : covered ⟨.t, .s, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem page_tt (c d e f : Hue) : covered ⟨.t, .t, c, d, e, f⟩ = true := by
  cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Every surjective three-color edge word on four labeled sites has one of
the nine representatives after the displayed site and hue relabeling. -/
theorem allWords : (w : Word) → covered w = true
  | ⟨.z, .z, c,d,e,f⟩ => page_zz c d e f
  | ⟨.z, .s, c,d,e,f⟩ => page_zs c d e f
  | ⟨.z, .t, c,d,e,f⟩ => page_zt c d e f
  | ⟨.s, .z, c,d,e,f⟩ => page_sz c d e f
  | ⟨.s, .s, c,d,e,f⟩ => page_ss c d e f
  | ⟨.s, .t, c,d,e,f⟩ => page_st c d e f
  | ⟨.t, .z, c,d,e,f⟩ => page_tz c d e f
  | ⟨.t, .s, c,d,e,f⟩ => page_ts c d e f
  | ⟨.t, .t, c,d,e,f⟩ => page_tt c d e f

#print axioms allWords
end Erdos132.FourPinColors
