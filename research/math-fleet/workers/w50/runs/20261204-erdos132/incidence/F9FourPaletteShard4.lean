import F9FourPaletteCore

namespace W50.F9FourPalette
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem palette40 (A : Finset Point) (hA : IsPalette A {2,3,5,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 78,point 71,point 70,point 61,point 36,point 32,point 23}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,5,7} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,5,7} A B hA hb hd

theorem palette41 (A : Finset Point) (hA : IsPalette A {2,3,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 77,point 72,point 43,point 41,point 36,point 7,point 5}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,5,8} A B hA hb hd

theorem palette42 (A : Finset Point) (hA : IsPalette A {2,3,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 75,point 74,point 42,point 41,point 37,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,6,7} A B hA hb hd

theorem palette43 (A : Finset Point) (hA : IsPalette A {2,3,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 75,point 74,point 42,point 41,point 37,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,6,8} A B hA hb hd

theorem palette44 (A : Finset Point) (hA : IsPalette A {2,3,7,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 79,point 75,point 74,point 42,point 41,point 37,point 8,point 4}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,3,7,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,3,7,8} A B hA hb hd

theorem palette45 (A : Finset Point) (hA : IsPalette A {2,4,5,6}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 69,point 60,point 48,point 39,point 30,point 18,point 9}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,5,6} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,5,6} A B hA hb hd

theorem palette46 (A : Finset Point) (hA : IsPalette A {2,4,5,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 71,point 61,point 49,point 39,point 32,point 20,point 10}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,5,7} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,5,7} A B hA hb hd

theorem palette47 (A : Finset Point) (hA : IsPalette A {2,4,5,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 69,point 60,point 48,point 39,point 30,point 18,point 9}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,5,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,5,8} A B hA hb hd

theorem palette48 (A : Finset Point) (hA : IsPalette A {2,4,6,7}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 63,point 57,point 45,point 39,point 33,point 21,point 15}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,6,7} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,6,7} A B hA hb hd

theorem palette49 (A : Finset Point) (hA : IsPalette A {2,4,6,8}) : A.card ≤ 9 := by
  let B : Finset Point := {point 0,point 78,point 74,point 66,point 57,point 33,point 18,point 15,point 13}
  have hb : B.card=9 := by decide
  have hd : ∀ a ∈ B, ∀ b ∈ B, a≠b → norm9 (a-b) ∉ ({2,4,6,8} : Finset (Fin 9)) := by decide
  exact of_packing {2,4,6,8} A B hA hb hd

end W50.F9FourPalette
#print axioms W50.F9FourPalette.palette40
#print axioms W50.F9FourPalette.palette41
#print axioms W50.F9FourPalette.palette42
#print axioms W50.F9FourPalette.palette43
#print axioms W50.F9FourPalette.palette44
#print axioms W50.F9FourPalette.palette45
#print axioms W50.F9FourPalette.palette46
#print axioms W50.F9FourPalette.palette47
#print axioms W50.F9FourPalette.palette48
#print axioms W50.F9FourPalette.palette49
