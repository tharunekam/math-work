import Std
namespace OMA.E107ReachBridge
abbrev Point := Fin 16
abbrev Small := Fin 15
abbrev Table := Point → Point → Point → Bool
def Quad (h : Table) (s : Bool) (a c d : Point) : Prop :=
  ∃ b, a < b ∧ b < c ∧ c < d ∧ h a b c = s ∧ h b c d = s

def Five (h : Table) (s : Bool) (a d e : Point) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = s ∧ h b c d = s ∧ h c d e = s

def NonAlternating (x y z : Bool) : Prop :=
  (x = false ∨ y = true ∨ z = false) ∧ (x = true ∨ y = false ∨ z = true)

structure RowLaws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    NonAlternating (h a b d) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a c d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h b c d) ∧
    NonAlternating (h a b c) (h a b d) (h a c d)
  uIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = true → h b c d = true → Quad h true a c d
  vIntro {a b c d : Point} : a < b → b < c → c < d →
    h a b c = false → h b c d = false → Quad h false a c d
  uFlag {a c d : Point} : Quad h true a c d → ∃ i, Quad h true a i d
  vNoFlag {a c d : Point} : Quad h false a c d → ¬ ∃ i, Quad h true a i d
  uTurn {a c d : Point} : Quad h true a c d → h a c d = true
  vTurn {a c d : Point} : Quad h false a c d → h a c d = false
  uStop {a c d e : Point} : Quad h true a c d → d < e → h c d e = false
  vGrow {a c d e : Point} : Quad h false a c d → d < e → h c d e = false → Five h false a d e
  zNoTurn {a b d e : Point} : Five h false a d e → a < b → b < e → h a b e = false
  zStop {a d e f : Point} : Five h false a d e → e < f → h d e f = true
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false


end OMA.E107ReachBridge
namespace OMA.E107ReachCNF
open OMA.E107ReachBridge
inductive Atom where
  | unused
  | orient (a b c : Point)
  | upper (a c d : Point)
  | lower (a c d : Point)
  | endpoint (a d : Point)
  | five (a d e : Point)
  deriving Inhabited, DecidableEq

private def entries : Array Atom := #[
  .unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8,
  .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15, .orient 0 2 3,
  .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11,
  .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5, .orient 0 3 6, .orient 0 3 7,
  .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15,
  .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9, .orient 0 4 10, .orient 0 4 11, .orient 0 4 12,
  .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10,
  .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14, .orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9,
  .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9,
  .orient 0 7 10, .orient 0 7 11, .orient 0 7 12, .orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10,
  .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12,
  .orient 0 9 13, .orient 0 9 14, .orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15,
  .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14,
  .orient 0 13 15, .orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8,
  .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4,
  .orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12,
  .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8, .orient 1 4 9,
  .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7,
  .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13, .orient 1 5 14, .orient 1 5 15,
  .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14,
  .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11, .orient 1 7 12, .orient 1 7 13, .orient 1 7 14,
  .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15,
  .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13, .orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12,
  .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13,
  .orient 1 12 14, .orient 1 12 15, .orient 1 13 14, .orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6,
  .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14,
  .orient 2 3 15, .orient 2 4 5, .orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11,
  .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9,
  .orient 2 5 10, .orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8,
  .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8,
  .orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9,
  .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10, .orient 2 9 11,
  .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14,
  .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13, .orient 2 12 14, .orient 2 12 15,
  .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9,
  .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14, .orient 3 4 15, .orient 3 5 6, .orient 3 5 7,
  .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15,
  .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10, .orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14,
  .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14,
  .orient 3 7 15, .orient 3 8 9, .orient 3 8 10, .orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15,
  .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12,
  .orient 3 10 13, .orient 3 10 14, .orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13,
  .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8,
  .orient 4 5 9, .orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7,
  .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15,
  .orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15,
  .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15, .orient 4 9 10,
  .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13,
  .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15, .orient 4 12 13, .orient 4 12 14,
  .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10,
  .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15, .orient 5 7 8, .orient 5 7 9, .orient 5 7 10,
  .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11,
  .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15, .orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13,
  .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12,
  .orient 5 11 13, .orient 5 11 14, .orient 5 11 15, .orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15,
  .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14,
  .orient 6 7 15, .orient 6 8 9, .orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15,
  .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12,
  .orient 6 10 13, .orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13,
  .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11,
  .orient 7 8 12, .orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13,
  .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12,
  .orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15,
  .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15, .orient 8 10 11,
  .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15,
  .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15, .orient 9 10 11, .orient 9 10 12,
  .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13,
  .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15, .orient 10 11 12, .orient 10 11 13, .orient 10 11 14,
  .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13,
  .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15, .orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15,
  .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6,
  .lower 0 2 6, .upper 0 2 7, .lower 0 2 7, .upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10,
  .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14,
  .lower 0 2 14, .upper 0 2 15, .lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6,
  .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10,
  .lower 0 3 10, .upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14,
  .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7,
  .lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11,
  .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14, .upper 0 4 15,
  .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9,
  .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12, .lower 0 5 12, .upper 0 5 13,
  .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8,
  .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10, .upper 0 6 11, .lower 0 6 11, .upper 0 6 12,
  .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8,
  .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10, .lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12,
  .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9,
  .lower 0 8 9, .upper 0 8 10, .lower 0 8 10, .upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13,
  .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11,
  .lower 0 9 11, .upper 0 9 12, .lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15,
  .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14,
  .lower 0 10 14, .upper 0 10 15, .lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14,
  .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15,
  .lower 0 12 15, .upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4,
  .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8,
  .lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12,
  .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15, .upper 1 4 5,
  .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9,
  .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12, .lower 1 4 12, .upper 1 4 13,
  .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7,
  .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9, .upper 1 5 10, .lower 1 5 10, .upper 1 5 11,
  .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15,
  .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8, .lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10,
  .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14,
  .lower 1 6 14, .upper 1 6 15, .lower 1 6 15, .upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10,
  .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14,
  .lower 1 7 14, .upper 1 7 15, .lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11,
  .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15,
  .lower 1 8 15, .upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13,
  .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12,
  .lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12,
  .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15, .upper 1 12 13,
  .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15,
  .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6, .lower 2 4 6, .upper 2 4 7,
  .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11,
  .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13, .upper 2 4 14, .lower 2 4 14, .upper 2 4 15,
  .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9,
  .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11, .lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13,
  .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8,
  .lower 2 6 8, .upper 2 6 9, .lower 2 6 9, .upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12,
  .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8,
  .lower 2 7 8, .upper 2 7 9, .lower 2 7 9, .upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12,
  .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9,
  .lower 2 8 9, .upper 2 8 10, .lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13,
  .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11,
  .lower 2 9 11, .upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15,
  .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14,
  .lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14,
  .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14, .upper 2 12 15,
  .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6,
  .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9, .lower 3 5 9, .upper 3 5 10,
  .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14,
  .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7, .upper 3 6 8, .lower 3 6 8, .upper 3 6 9,
  .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13,
  .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15, .lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9,
  .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13,
  .lower 3 7 13, .upper 3 7 14, .lower 3 7 14, .upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10,
  .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14,
  .lower 3 8 14, .upper 3 8 15, .lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12,
  .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11,
  .lower 3 10 11, .upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15,
  .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15,
  .lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14,
  .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7, .upper 4 6 8,
  .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12,
  .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15, .lower 4 6 15, .upper 4 7 8,
  .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12,
  .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14, .upper 4 7 15, .lower 4 7 15, .upper 4 8 9,
  .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13,
  .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15, .lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11,
  .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15,
  .lower 4 9 15, .upper 4 10 11, .lower 4 10 11, .upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14,
  .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14,
  .lower 4 11 14, .upper 4 11 15, .lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15,
  .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8,
  .lower 5 7 8, .upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12,
  .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9,
  .lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13,
  .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10, .upper 5 9 11,
  .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15,
  .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13, .lower 5 10 13, .upper 5 10 14,
  .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14,
  .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13, .upper 5 12 14, .lower 5 12 14, .upper 5 12 15,
  .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9,
  .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11, .lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13,
  .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11,
  .lower 6 9 11, .upper 6 9 12, .lower 6 9 12, .upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15,
  .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14,
  .lower 6 10 14, .upper 6 10 15, .lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14,
  .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15,
  .lower 6 12 15, .upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10,
  .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14,
  .lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13,
  .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12, .upper 7 11 13,
  .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14,
  .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15, .lower 7 13 15, .upper 7 14 15,
  .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14,
  .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12, .upper 8 11 13, .lower 8 11 13, .upper 8 11 14,
  .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15,
  .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15, .lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12,
  .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13,
  .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15, .lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15,
  .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15,
  .lower 10 12 15, .upper 10 13 14, .lower 10 13 14, .upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14,
  .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3,
  .five 0 3 4, .five 0 3 5, .five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11,
  .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7,
  .five 0 4 8, .five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15,
  .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12,
  .five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10,
  .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8, .five 0 7 9,
  .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9,
  .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15, .endpoint 0 9, .five 0 9 10,
  .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12,
  .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12, .five 0 11 13, .five 0 11 14, .five 0 11 15,
  .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14,
  .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5, .five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9,
  .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6,
  .five 1 5 7, .five 1 5 8, .five 1 5 9, .five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14,
  .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12,
  .five 1 6 13, .five 1 6 14, .five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11,
  .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11,
  .five 1 8 12, .five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12,
  .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14,
  .five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13,
  .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15, .endpoint 1 15,
  .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12,
  .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8, .five 2 6 9, .five 2 6 10,
  .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9,
  .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14, .five 2 7 15, .endpoint 2 8, .five 2 8 9,
  .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10,
  .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15, .endpoint 2 10, .five 2 10 11, .five 2 10 12,
  .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15,
  .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15, .endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14,
  .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11,
  .five 3 6 12, .five 3 6 13, .five 3 6 14, .five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10,
  .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10,
  .five 3 8 11, .five 3 8 12, .five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11,
  .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13,
  .five 3 10 14, .five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12,
  .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15,
  .endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13,
  .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12, .five 4 8 13,
  .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14,
  .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14, .five 4 10 15, .endpoint 4 11,
  .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15,
  .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15, .endpoint 4 15, .endpoint 5 8, .five 5 8 9,
  .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10,
  .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14, .five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12,
  .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15,
  .endpoint 5 12, .five 5 12 13, .five 5 12 14, .five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14,
  .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14,
  .five 6 9 15, .endpoint 6 10, .five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11,
  .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15,
  .endpoint 6 13, .five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11,
  .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14,
  .five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15,
  .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14, .five 8 11 15,
  .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14,
  .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15, .endpoint 9 13, .five 9 13 14,
  .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14,
  .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15]

private def pairs (n : Nat) := n * (n-1) / 2
private def triples (n : Nat) := n * (n-1) * (n-2) / 6

private def lexTriple (n a b c : Nat) : Nat :=
  triples n - triples (n-a) + (pairs (n-1-a) - pairs (n-b)) + (c-b)

private def shortChainId (a c d : Point) :=
  561 + 2 * (lexTriple 15 a.val (c.val-1) (d.val-1) - 1)

private def endpointId (a d : Point) :=
  1471 + (455 - triples (15-a.val)) + (pairs (14-a.val) - pairs (17-d.val))

def Atom.index : Atom → Nat
  | .unused => 0
  | .orient a b c => lexTriple 16 a.val b.val c.val
  | .upper a c d => shortChainId a c d
  | .lower a c d => shortChainId a c d + 1
  | .endpoint a d => endpointId a d
  | .five a d e => endpointId a d + (e.val-d.val)

def Atom.OK : Atom → Bool
  | .unused => true
  | .orient a b c => decide (a < b ∧ b < c)
  | .upper a c d | .lower a c d => decide (a.val + 2 ≤ c.val ∧ c < d)
  | .endpoint a d => decide (a.val + 3 ≤ d.val)
  | .five a d e => decide (a.val + 3 ≤ d.val ∧ d < e)

abbrev tabRead (x : Atom) := entries[x.index]?

structure Segment (α : Type) where
  values : List α
  count : Nat
  lookup : Nat → Option α
  length_eq : values.length = count
  lookup_eq : ∀ i, values[i]? = lookup i

def Segment.leaf (n : Nat) (xs : List α) (hn : xs.length = n) : Segment α :=
  ⟨xs, n, fun i => xs[i]?, hn, fun _ => rfl⟩

def Segment.join (n : Nat) (l r : Segment α) (hn : l.count + r.count = n) :
    Segment α where
  values := l.values ++ r.values
  count := n
  lookup i := if i < l.count then l.lookup i else r.lookup (i-l.count)
  length_eq := by rw [List.length_append,l.length_eq,r.length_eq,hn]
  lookup_eq i := by
    by_cases hi : i < l.count
    · rw [if_pos hi, List.getElem?_append_left (l.length_eq.symm ▸ hi)]
      exact l.lookup_eq i
    · rw [if_neg hi, List.getElem?_append_right (l.length_eq.symm ▸ Nat.le_of_not_gt hi),
          l.length_eq]
      exact r.lookup_eq _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem arrayReadOfListEq (a : Array α) (xs : List α) (h : a.toList = xs) (i : Nat) :
    a[i]? = xs[i]? := by rw [← h, Array.getElem?_toList]

private def atomBlock0to15 : Segment Atom := Segment.leaf 15 [.unused, .orient 0 1 2, .orient 0 1 3, .orient 0 1 4, .orient 0 1 5, .orient 0 1 6, .orient 0 1 7, .orient 0 1 8, .orient 0 1 9, .orient 0 1 10, .orient 0 1 11, .orient 0 1 12, .orient 0 1 13, .orient 0 1 14, .orient 0 1 15] rfl
private def atomBlock15to30 : Segment Atom := Segment.leaf 15 [.orient 0 2 3, .orient 0 2 4, .orient 0 2 5, .orient 0 2 6, .orient 0 2 7, .orient 0 2 8, .orient 0 2 9, .orient 0 2 10, .orient 0 2 11, .orient 0 2 12, .orient 0 2 13, .orient 0 2 14, .orient 0 2 15, .orient 0 3 4, .orient 0 3 5] rfl
private def atomBlock0to30 : Segment Atom := Segment.join 30 atomBlock0to15 atomBlock15to30 rfl
private def atomBlock30to45 : Segment Atom := Segment.leaf 15 [.orient 0 3 6, .orient 0 3 7, .orient 0 3 8, .orient 0 3 9, .orient 0 3 10, .orient 0 3 11, .orient 0 3 12, .orient 0 3 13, .orient 0 3 14, .orient 0 3 15, .orient 0 4 5, .orient 0 4 6, .orient 0 4 7, .orient 0 4 8, .orient 0 4 9] rfl
private def atomBlock45to60 : Segment Atom := Segment.leaf 15 [.orient 0 4 10, .orient 0 4 11, .orient 0 4 12, .orient 0 4 13, .orient 0 4 14, .orient 0 4 15, .orient 0 5 6, .orient 0 5 7, .orient 0 5 8, .orient 0 5 9, .orient 0 5 10, .orient 0 5 11, .orient 0 5 12, .orient 0 5 13, .orient 0 5 14] rfl
private def atomBlock30to60 : Segment Atom := Segment.join 30 atomBlock30to45 atomBlock45to60 rfl
private def atomBlock0to60 : Segment Atom := Segment.join 60 atomBlock0to30 atomBlock30to60 rfl
private def atomBlock60to75 : Segment Atom := Segment.leaf 15 [.orient 0 5 15, .orient 0 6 7, .orient 0 6 8, .orient 0 6 9, .orient 0 6 10, .orient 0 6 11, .orient 0 6 12, .orient 0 6 13, .orient 0 6 14, .orient 0 6 15, .orient 0 7 8, .orient 0 7 9, .orient 0 7 10, .orient 0 7 11, .orient 0 7 12] rfl
private def atomBlock75to90 : Segment Atom := Segment.leaf 15 [.orient 0 7 13, .orient 0 7 14, .orient 0 7 15, .orient 0 8 9, .orient 0 8 10, .orient 0 8 11, .orient 0 8 12, .orient 0 8 13, .orient 0 8 14, .orient 0 8 15, .orient 0 9 10, .orient 0 9 11, .orient 0 9 12, .orient 0 9 13, .orient 0 9 14] rfl
private def atomBlock60to90 : Segment Atom := Segment.join 30 atomBlock60to75 atomBlock75to90 rfl
private def atomBlock90to105 : Segment Atom := Segment.leaf 15 [.orient 0 9 15, .orient 0 10 11, .orient 0 10 12, .orient 0 10 13, .orient 0 10 14, .orient 0 10 15, .orient 0 11 12, .orient 0 11 13, .orient 0 11 14, .orient 0 11 15, .orient 0 12 13, .orient 0 12 14, .orient 0 12 15, .orient 0 13 14, .orient 0 13 15] rfl
private def atomBlock105to120 : Segment Atom := Segment.leaf 15 [.orient 0 14 15, .orient 1 2 3, .orient 1 2 4, .orient 1 2 5, .orient 1 2 6, .orient 1 2 7, .orient 1 2 8, .orient 1 2 9, .orient 1 2 10, .orient 1 2 11, .orient 1 2 12, .orient 1 2 13, .orient 1 2 14, .orient 1 2 15, .orient 1 3 4] rfl
private def atomBlock90to120 : Segment Atom := Segment.join 30 atomBlock90to105 atomBlock105to120 rfl
private def atomBlock60to120 : Segment Atom := Segment.join 60 atomBlock60to90 atomBlock90to120 rfl
private def atomBlock0to120 : Segment Atom := Segment.join 120 atomBlock0to60 atomBlock60to120 rfl
private def atomBlock120to135 : Segment Atom := Segment.leaf 15 [.orient 1 3 5, .orient 1 3 6, .orient 1 3 7, .orient 1 3 8, .orient 1 3 9, .orient 1 3 10, .orient 1 3 11, .orient 1 3 12, .orient 1 3 13, .orient 1 3 14, .orient 1 3 15, .orient 1 4 5, .orient 1 4 6, .orient 1 4 7, .orient 1 4 8] rfl
private def atomBlock135to150 : Segment Atom := Segment.leaf 15 [.orient 1 4 9, .orient 1 4 10, .orient 1 4 11, .orient 1 4 12, .orient 1 4 13, .orient 1 4 14, .orient 1 4 15, .orient 1 5 6, .orient 1 5 7, .orient 1 5 8, .orient 1 5 9, .orient 1 5 10, .orient 1 5 11, .orient 1 5 12, .orient 1 5 13] rfl
private def atomBlock120to150 : Segment Atom := Segment.join 30 atomBlock120to135 atomBlock135to150 rfl
private def atomBlock150to165 : Segment Atom := Segment.leaf 15 [.orient 1 5 14, .orient 1 5 15, .orient 1 6 7, .orient 1 6 8, .orient 1 6 9, .orient 1 6 10, .orient 1 6 11, .orient 1 6 12, .orient 1 6 13, .orient 1 6 14, .orient 1 6 15, .orient 1 7 8, .orient 1 7 9, .orient 1 7 10, .orient 1 7 11] rfl
private def atomBlock165to180 : Segment Atom := Segment.leaf 15 [.orient 1 7 12, .orient 1 7 13, .orient 1 7 14, .orient 1 7 15, .orient 1 8 9, .orient 1 8 10, .orient 1 8 11, .orient 1 8 12, .orient 1 8 13, .orient 1 8 14, .orient 1 8 15, .orient 1 9 10, .orient 1 9 11, .orient 1 9 12, .orient 1 9 13] rfl
private def atomBlock150to180 : Segment Atom := Segment.join 30 atomBlock150to165 atomBlock165to180 rfl
private def atomBlock120to180 : Segment Atom := Segment.join 60 atomBlock120to150 atomBlock150to180 rfl
private def atomBlock180to195 : Segment Atom := Segment.leaf 15 [.orient 1 9 14, .orient 1 9 15, .orient 1 10 11, .orient 1 10 12, .orient 1 10 13, .orient 1 10 14, .orient 1 10 15, .orient 1 11 12, .orient 1 11 13, .orient 1 11 14, .orient 1 11 15, .orient 1 12 13, .orient 1 12 14, .orient 1 12 15, .orient 1 13 14] rfl
private def atomBlock195to210 : Segment Atom := Segment.leaf 15 [.orient 1 13 15, .orient 1 14 15, .orient 2 3 4, .orient 2 3 5, .orient 2 3 6, .orient 2 3 7, .orient 2 3 8, .orient 2 3 9, .orient 2 3 10, .orient 2 3 11, .orient 2 3 12, .orient 2 3 13, .orient 2 3 14, .orient 2 3 15, .orient 2 4 5] rfl
private def atomBlock180to210 : Segment Atom := Segment.join 30 atomBlock180to195 atomBlock195to210 rfl
private def atomBlock210to225 : Segment Atom := Segment.leaf 15 [.orient 2 4 6, .orient 2 4 7, .orient 2 4 8, .orient 2 4 9, .orient 2 4 10, .orient 2 4 11, .orient 2 4 12, .orient 2 4 13, .orient 2 4 14, .orient 2 4 15, .orient 2 5 6, .orient 2 5 7, .orient 2 5 8, .orient 2 5 9, .orient 2 5 10] rfl
private def atomBlock225to240 : Segment Atom := Segment.leaf 15 [.orient 2 5 11, .orient 2 5 12, .orient 2 5 13, .orient 2 5 14, .orient 2 5 15, .orient 2 6 7, .orient 2 6 8, .orient 2 6 9, .orient 2 6 10, .orient 2 6 11, .orient 2 6 12, .orient 2 6 13, .orient 2 6 14, .orient 2 6 15, .orient 2 7 8] rfl
private def atomBlock210to240 : Segment Atom := Segment.join 30 atomBlock210to225 atomBlock225to240 rfl
private def atomBlock180to240 : Segment Atom := Segment.join 60 atomBlock180to210 atomBlock210to240 rfl
private def atomBlock120to240 : Segment Atom := Segment.join 120 atomBlock120to180 atomBlock180to240 rfl
private def atomBlock0to240 : Segment Atom := Segment.join 240 atomBlock0to120 atomBlock120to240 rfl
private def atomBlock240to255 : Segment Atom := Segment.leaf 15 [.orient 2 7 9, .orient 2 7 10, .orient 2 7 11, .orient 2 7 12, .orient 2 7 13, .orient 2 7 14, .orient 2 7 15, .orient 2 8 9, .orient 2 8 10, .orient 2 8 11, .orient 2 8 12, .orient 2 8 13, .orient 2 8 14, .orient 2 8 15, .orient 2 9 10] rfl
private def atomBlock255to270 : Segment Atom := Segment.leaf 15 [.orient 2 9 11, .orient 2 9 12, .orient 2 9 13, .orient 2 9 14, .orient 2 9 15, .orient 2 10 11, .orient 2 10 12, .orient 2 10 13, .orient 2 10 14, .orient 2 10 15, .orient 2 11 12, .orient 2 11 13, .orient 2 11 14, .orient 2 11 15, .orient 2 12 13] rfl
private def atomBlock240to270 : Segment Atom := Segment.join 30 atomBlock240to255 atomBlock255to270 rfl
private def atomBlock270to285 : Segment Atom := Segment.leaf 15 [.orient 2 12 14, .orient 2 12 15, .orient 2 13 14, .orient 2 13 15, .orient 2 14 15, .orient 3 4 5, .orient 3 4 6, .orient 3 4 7, .orient 3 4 8, .orient 3 4 9, .orient 3 4 10, .orient 3 4 11, .orient 3 4 12, .orient 3 4 13, .orient 3 4 14] rfl
private def atomBlock285to300 : Segment Atom := Segment.leaf 15 [.orient 3 4 15, .orient 3 5 6, .orient 3 5 7, .orient 3 5 8, .orient 3 5 9, .orient 3 5 10, .orient 3 5 11, .orient 3 5 12, .orient 3 5 13, .orient 3 5 14, .orient 3 5 15, .orient 3 6 7, .orient 3 6 8, .orient 3 6 9, .orient 3 6 10] rfl
private def atomBlock270to300 : Segment Atom := Segment.join 30 atomBlock270to285 atomBlock285to300 rfl
private def atomBlock240to300 : Segment Atom := Segment.join 60 atomBlock240to270 atomBlock270to300 rfl
private def atomBlock300to315 : Segment Atom := Segment.leaf 15 [.orient 3 6 11, .orient 3 6 12, .orient 3 6 13, .orient 3 6 14, .orient 3 6 15, .orient 3 7 8, .orient 3 7 9, .orient 3 7 10, .orient 3 7 11, .orient 3 7 12, .orient 3 7 13, .orient 3 7 14, .orient 3 7 15, .orient 3 8 9, .orient 3 8 10] rfl
private def atomBlock315to330 : Segment Atom := Segment.leaf 15 [.orient 3 8 11, .orient 3 8 12, .orient 3 8 13, .orient 3 8 14, .orient 3 8 15, .orient 3 9 10, .orient 3 9 11, .orient 3 9 12, .orient 3 9 13, .orient 3 9 14, .orient 3 9 15, .orient 3 10 11, .orient 3 10 12, .orient 3 10 13, .orient 3 10 14] rfl
private def atomBlock300to330 : Segment Atom := Segment.join 30 atomBlock300to315 atomBlock315to330 rfl
private def atomBlock330to345 : Segment Atom := Segment.leaf 15 [.orient 3 10 15, .orient 3 11 12, .orient 3 11 13, .orient 3 11 14, .orient 3 11 15, .orient 3 12 13, .orient 3 12 14, .orient 3 12 15, .orient 3 13 14, .orient 3 13 15, .orient 3 14 15, .orient 4 5 6, .orient 4 5 7, .orient 4 5 8, .orient 4 5 9] rfl
private def atomBlock345to360 : Segment Atom := Segment.leaf 15 [.orient 4 5 10, .orient 4 5 11, .orient 4 5 12, .orient 4 5 13, .orient 4 5 14, .orient 4 5 15, .orient 4 6 7, .orient 4 6 8, .orient 4 6 9, .orient 4 6 10, .orient 4 6 11, .orient 4 6 12, .orient 4 6 13, .orient 4 6 14, .orient 4 6 15] rfl
private def atomBlock330to360 : Segment Atom := Segment.join 30 atomBlock330to345 atomBlock345to360 rfl
private def atomBlock300to360 : Segment Atom := Segment.join 60 atomBlock300to330 atomBlock330to360 rfl
private def atomBlock240to360 : Segment Atom := Segment.join 120 atomBlock240to300 atomBlock300to360 rfl
private def atomBlock360to375 : Segment Atom := Segment.leaf 15 [.orient 4 7 8, .orient 4 7 9, .orient 4 7 10, .orient 4 7 11, .orient 4 7 12, .orient 4 7 13, .orient 4 7 14, .orient 4 7 15, .orient 4 8 9, .orient 4 8 10, .orient 4 8 11, .orient 4 8 12, .orient 4 8 13, .orient 4 8 14, .orient 4 8 15] rfl
private def atomBlock375to390 : Segment Atom := Segment.leaf 15 [.orient 4 9 10, .orient 4 9 11, .orient 4 9 12, .orient 4 9 13, .orient 4 9 14, .orient 4 9 15, .orient 4 10 11, .orient 4 10 12, .orient 4 10 13, .orient 4 10 14, .orient 4 10 15, .orient 4 11 12, .orient 4 11 13, .orient 4 11 14, .orient 4 11 15] rfl
private def atomBlock360to390 : Segment Atom := Segment.join 30 atomBlock360to375 atomBlock375to390 rfl
private def atomBlock390to405 : Segment Atom := Segment.leaf 15 [.orient 4 12 13, .orient 4 12 14, .orient 4 12 15, .orient 4 13 14, .orient 4 13 15, .orient 4 14 15, .orient 5 6 7, .orient 5 6 8, .orient 5 6 9, .orient 5 6 10, .orient 5 6 11, .orient 5 6 12, .orient 5 6 13, .orient 5 6 14, .orient 5 6 15] rfl
private def atomBlock405to420 : Segment Atom := Segment.leaf 15 [.orient 5 7 8, .orient 5 7 9, .orient 5 7 10, .orient 5 7 11, .orient 5 7 12, .orient 5 7 13, .orient 5 7 14, .orient 5 7 15, .orient 5 8 9, .orient 5 8 10, .orient 5 8 11, .orient 5 8 12, .orient 5 8 13, .orient 5 8 14, .orient 5 8 15] rfl
private def atomBlock390to420 : Segment Atom := Segment.join 30 atomBlock390to405 atomBlock405to420 rfl
private def atomBlock360to420 : Segment Atom := Segment.join 60 atomBlock360to390 atomBlock390to420 rfl
private def atomBlock420to435 : Segment Atom := Segment.leaf 15 [.orient 5 9 10, .orient 5 9 11, .orient 5 9 12, .orient 5 9 13, .orient 5 9 14, .orient 5 9 15, .orient 5 10 11, .orient 5 10 12, .orient 5 10 13, .orient 5 10 14, .orient 5 10 15, .orient 5 11 12, .orient 5 11 13, .orient 5 11 14, .orient 5 11 15] rfl
private def atomBlock435to450 : Segment Atom := Segment.leaf 15 [.orient 5 12 13, .orient 5 12 14, .orient 5 12 15, .orient 5 13 14, .orient 5 13 15, .orient 5 14 15, .orient 6 7 8, .orient 6 7 9, .orient 6 7 10, .orient 6 7 11, .orient 6 7 12, .orient 6 7 13, .orient 6 7 14, .orient 6 7 15, .orient 6 8 9] rfl
private def atomBlock420to450 : Segment Atom := Segment.join 30 atomBlock420to435 atomBlock435to450 rfl
private def atomBlock450to465 : Segment Atom := Segment.leaf 15 [.orient 6 8 10, .orient 6 8 11, .orient 6 8 12, .orient 6 8 13, .orient 6 8 14, .orient 6 8 15, .orient 6 9 10, .orient 6 9 11, .orient 6 9 12, .orient 6 9 13, .orient 6 9 14, .orient 6 9 15, .orient 6 10 11, .orient 6 10 12, .orient 6 10 13] rfl
private def atomBlock465to481 : Segment Atom := Segment.leaf 16 [.orient 6 10 14, .orient 6 10 15, .orient 6 11 12, .orient 6 11 13, .orient 6 11 14, .orient 6 11 15, .orient 6 12 13, .orient 6 12 14, .orient 6 12 15, .orient 6 13 14, .orient 6 13 15, .orient 6 14 15, .orient 7 8 9, .orient 7 8 10, .orient 7 8 11, .orient 7 8 12] rfl
private def atomBlock450to481 : Segment Atom := Segment.join 31 atomBlock450to465 atomBlock465to481 rfl
private def atomBlock420to481 : Segment Atom := Segment.join 61 atomBlock420to450 atomBlock450to481 rfl
private def atomBlock360to481 : Segment Atom := Segment.join 121 atomBlock360to420 atomBlock420to481 rfl
private def atomBlock240to481 : Segment Atom := Segment.join 241 atomBlock240to360 atomBlock360to481 rfl
private def atomBlock0to481 : Segment Atom := Segment.join 481 atomBlock0to240 atomBlock240to481 rfl
private def atomBlock481to496 : Segment Atom := Segment.leaf 15 [.orient 7 8 13, .orient 7 8 14, .orient 7 8 15, .orient 7 9 10, .orient 7 9 11, .orient 7 9 12, .orient 7 9 13, .orient 7 9 14, .orient 7 9 15, .orient 7 10 11, .orient 7 10 12, .orient 7 10 13, .orient 7 10 14, .orient 7 10 15, .orient 7 11 12] rfl
private def atomBlock496to511 : Segment Atom := Segment.leaf 15 [.orient 7 11 13, .orient 7 11 14, .orient 7 11 15, .orient 7 12 13, .orient 7 12 14, .orient 7 12 15, .orient 7 13 14, .orient 7 13 15, .orient 7 14 15, .orient 8 9 10, .orient 8 9 11, .orient 8 9 12, .orient 8 9 13, .orient 8 9 14, .orient 8 9 15] rfl
private def atomBlock481to511 : Segment Atom := Segment.join 30 atomBlock481to496 atomBlock496to511 rfl
private def atomBlock511to526 : Segment Atom := Segment.leaf 15 [.orient 8 10 11, .orient 8 10 12, .orient 8 10 13, .orient 8 10 14, .orient 8 10 15, .orient 8 11 12, .orient 8 11 13, .orient 8 11 14, .orient 8 11 15, .orient 8 12 13, .orient 8 12 14, .orient 8 12 15, .orient 8 13 14, .orient 8 13 15, .orient 8 14 15] rfl
private def atomBlock526to541 : Segment Atom := Segment.leaf 15 [.orient 9 10 11, .orient 9 10 12, .orient 9 10 13, .orient 9 10 14, .orient 9 10 15, .orient 9 11 12, .orient 9 11 13, .orient 9 11 14, .orient 9 11 15, .orient 9 12 13, .orient 9 12 14, .orient 9 12 15, .orient 9 13 14, .orient 9 13 15, .orient 9 14 15] rfl
private def atomBlock511to541 : Segment Atom := Segment.join 30 atomBlock511to526 atomBlock526to541 rfl
private def atomBlock481to541 : Segment Atom := Segment.join 60 atomBlock481to511 atomBlock511to541 rfl
private def atomBlock541to556 : Segment Atom := Segment.leaf 15 [.orient 10 11 12, .orient 10 11 13, .orient 10 11 14, .orient 10 11 15, .orient 10 12 13, .orient 10 12 14, .orient 10 12 15, .orient 10 13 14, .orient 10 13 15, .orient 10 14 15, .orient 11 12 13, .orient 11 12 14, .orient 11 12 15, .orient 11 13 14, .orient 11 13 15] rfl
private def atomBlock556to571 : Segment Atom := Segment.leaf 15 [.orient 11 14 15, .orient 12 13 14, .orient 12 13 15, .orient 12 14 15, .orient 13 14 15, .upper 0 2 3, .lower 0 2 3, .upper 0 2 4, .lower 0 2 4, .upper 0 2 5, .lower 0 2 5, .upper 0 2 6, .lower 0 2 6, .upper 0 2 7, .lower 0 2 7] rfl
private def atomBlock541to571 : Segment Atom := Segment.join 30 atomBlock541to556 atomBlock556to571 rfl
private def atomBlock571to586 : Segment Atom := Segment.leaf 15 [.upper 0 2 8, .lower 0 2 8, .upper 0 2 9, .lower 0 2 9, .upper 0 2 10, .lower 0 2 10, .upper 0 2 11, .lower 0 2 11, .upper 0 2 12, .lower 0 2 12, .upper 0 2 13, .lower 0 2 13, .upper 0 2 14, .lower 0 2 14, .upper 0 2 15] rfl
private def atomBlock586to601 : Segment Atom := Segment.leaf 15 [.lower 0 2 15, .upper 0 3 4, .lower 0 3 4, .upper 0 3 5, .lower 0 3 5, .upper 0 3 6, .lower 0 3 6, .upper 0 3 7, .lower 0 3 7, .upper 0 3 8, .lower 0 3 8, .upper 0 3 9, .lower 0 3 9, .upper 0 3 10, .lower 0 3 10] rfl
private def atomBlock571to601 : Segment Atom := Segment.join 30 atomBlock571to586 atomBlock586to601 rfl
private def atomBlock541to601 : Segment Atom := Segment.join 60 atomBlock541to571 atomBlock571to601 rfl
private def atomBlock481to601 : Segment Atom := Segment.join 120 atomBlock481to541 atomBlock541to601 rfl
private def atomBlock601to616 : Segment Atom := Segment.leaf 15 [.upper 0 3 11, .lower 0 3 11, .upper 0 3 12, .lower 0 3 12, .upper 0 3 13, .lower 0 3 13, .upper 0 3 14, .lower 0 3 14, .upper 0 3 15, .lower 0 3 15, .upper 0 4 5, .lower 0 4 5, .upper 0 4 6, .lower 0 4 6, .upper 0 4 7] rfl
private def atomBlock616to631 : Segment Atom := Segment.leaf 15 [.lower 0 4 7, .upper 0 4 8, .lower 0 4 8, .upper 0 4 9, .lower 0 4 9, .upper 0 4 10, .lower 0 4 10, .upper 0 4 11, .lower 0 4 11, .upper 0 4 12, .lower 0 4 12, .upper 0 4 13, .lower 0 4 13, .upper 0 4 14, .lower 0 4 14] rfl
private def atomBlock601to631 : Segment Atom := Segment.join 30 atomBlock601to616 atomBlock616to631 rfl
private def atomBlock631to646 : Segment Atom := Segment.leaf 15 [.upper 0 4 15, .lower 0 4 15, .upper 0 5 6, .lower 0 5 6, .upper 0 5 7, .lower 0 5 7, .upper 0 5 8, .lower 0 5 8, .upper 0 5 9, .lower 0 5 9, .upper 0 5 10, .lower 0 5 10, .upper 0 5 11, .lower 0 5 11, .upper 0 5 12] rfl
private def atomBlock646to661 : Segment Atom := Segment.leaf 15 [.lower 0 5 12, .upper 0 5 13, .lower 0 5 13, .upper 0 5 14, .lower 0 5 14, .upper 0 5 15, .lower 0 5 15, .upper 0 6 7, .lower 0 6 7, .upper 0 6 8, .lower 0 6 8, .upper 0 6 9, .lower 0 6 9, .upper 0 6 10, .lower 0 6 10] rfl
private def atomBlock631to661 : Segment Atom := Segment.join 30 atomBlock631to646 atomBlock646to661 rfl
private def atomBlock601to661 : Segment Atom := Segment.join 60 atomBlock601to631 atomBlock631to661 rfl
private def atomBlock661to676 : Segment Atom := Segment.leaf 15 [.upper 0 6 11, .lower 0 6 11, .upper 0 6 12, .lower 0 6 12, .upper 0 6 13, .lower 0 6 13, .upper 0 6 14, .lower 0 6 14, .upper 0 6 15, .lower 0 6 15, .upper 0 7 8, .lower 0 7 8, .upper 0 7 9, .lower 0 7 9, .upper 0 7 10] rfl
private def atomBlock676to691 : Segment Atom := Segment.leaf 15 [.lower 0 7 10, .upper 0 7 11, .lower 0 7 11, .upper 0 7 12, .lower 0 7 12, .upper 0 7 13, .lower 0 7 13, .upper 0 7 14, .lower 0 7 14, .upper 0 7 15, .lower 0 7 15, .upper 0 8 9, .lower 0 8 9, .upper 0 8 10, .lower 0 8 10] rfl
private def atomBlock661to691 : Segment Atom := Segment.join 30 atomBlock661to676 atomBlock676to691 rfl
private def atomBlock691to706 : Segment Atom := Segment.leaf 15 [.upper 0 8 11, .lower 0 8 11, .upper 0 8 12, .lower 0 8 12, .upper 0 8 13, .lower 0 8 13, .upper 0 8 14, .lower 0 8 14, .upper 0 8 15, .lower 0 8 15, .upper 0 9 10, .lower 0 9 10, .upper 0 9 11, .lower 0 9 11, .upper 0 9 12] rfl
private def atomBlock706to722 : Segment Atom := Segment.leaf 16 [.lower 0 9 12, .upper 0 9 13, .lower 0 9 13, .upper 0 9 14, .lower 0 9 14, .upper 0 9 15, .lower 0 9 15, .upper 0 10 11, .lower 0 10 11, .upper 0 10 12, .lower 0 10 12, .upper 0 10 13, .lower 0 10 13, .upper 0 10 14, .lower 0 10 14, .upper 0 10 15] rfl
private def atomBlock691to722 : Segment Atom := Segment.join 31 atomBlock691to706 atomBlock706to722 rfl
private def atomBlock661to722 : Segment Atom := Segment.join 61 atomBlock661to691 atomBlock691to722 rfl
private def atomBlock601to722 : Segment Atom := Segment.join 121 atomBlock601to661 atomBlock661to722 rfl
private def atomBlock481to722 : Segment Atom := Segment.join 241 atomBlock481to601 atomBlock601to722 rfl
private def atomBlock722to737 : Segment Atom := Segment.leaf 15 [.lower 0 10 15, .upper 0 11 12, .lower 0 11 12, .upper 0 11 13, .lower 0 11 13, .upper 0 11 14, .lower 0 11 14, .upper 0 11 15, .lower 0 11 15, .upper 0 12 13, .lower 0 12 13, .upper 0 12 14, .lower 0 12 14, .upper 0 12 15, .lower 0 12 15] rfl
private def atomBlock737to752 : Segment Atom := Segment.leaf 15 [.upper 0 13 14, .lower 0 13 14, .upper 0 13 15, .lower 0 13 15, .upper 0 14 15, .lower 0 14 15, .upper 1 3 4, .lower 1 3 4, .upper 1 3 5, .lower 1 3 5, .upper 1 3 6, .lower 1 3 6, .upper 1 3 7, .lower 1 3 7, .upper 1 3 8] rfl
private def atomBlock722to752 : Segment Atom := Segment.join 30 atomBlock722to737 atomBlock737to752 rfl
private def atomBlock752to767 : Segment Atom := Segment.leaf 15 [.lower 1 3 8, .upper 1 3 9, .lower 1 3 9, .upper 1 3 10, .lower 1 3 10, .upper 1 3 11, .lower 1 3 11, .upper 1 3 12, .lower 1 3 12, .upper 1 3 13, .lower 1 3 13, .upper 1 3 14, .lower 1 3 14, .upper 1 3 15, .lower 1 3 15] rfl
private def atomBlock767to782 : Segment Atom := Segment.leaf 15 [.upper 1 4 5, .lower 1 4 5, .upper 1 4 6, .lower 1 4 6, .upper 1 4 7, .lower 1 4 7, .upper 1 4 8, .lower 1 4 8, .upper 1 4 9, .lower 1 4 9, .upper 1 4 10, .lower 1 4 10, .upper 1 4 11, .lower 1 4 11, .upper 1 4 12] rfl
private def atomBlock752to782 : Segment Atom := Segment.join 30 atomBlock752to767 atomBlock767to782 rfl
private def atomBlock722to782 : Segment Atom := Segment.join 60 atomBlock722to752 atomBlock752to782 rfl
private def atomBlock782to797 : Segment Atom := Segment.leaf 15 [.lower 1 4 12, .upper 1 4 13, .lower 1 4 13, .upper 1 4 14, .lower 1 4 14, .upper 1 4 15, .lower 1 4 15, .upper 1 5 6, .lower 1 5 6, .upper 1 5 7, .lower 1 5 7, .upper 1 5 8, .lower 1 5 8, .upper 1 5 9, .lower 1 5 9] rfl
private def atomBlock797to812 : Segment Atom := Segment.leaf 15 [.upper 1 5 10, .lower 1 5 10, .upper 1 5 11, .lower 1 5 11, .upper 1 5 12, .lower 1 5 12, .upper 1 5 13, .lower 1 5 13, .upper 1 5 14, .lower 1 5 14, .upper 1 5 15, .lower 1 5 15, .upper 1 6 7, .lower 1 6 7, .upper 1 6 8] rfl
private def atomBlock782to812 : Segment Atom := Segment.join 30 atomBlock782to797 atomBlock797to812 rfl
private def atomBlock812to827 : Segment Atom := Segment.leaf 15 [.lower 1 6 8, .upper 1 6 9, .lower 1 6 9, .upper 1 6 10, .lower 1 6 10, .upper 1 6 11, .lower 1 6 11, .upper 1 6 12, .lower 1 6 12, .upper 1 6 13, .lower 1 6 13, .upper 1 6 14, .lower 1 6 14, .upper 1 6 15, .lower 1 6 15] rfl
private def atomBlock827to842 : Segment Atom := Segment.leaf 15 [.upper 1 7 8, .lower 1 7 8, .upper 1 7 9, .lower 1 7 9, .upper 1 7 10, .lower 1 7 10, .upper 1 7 11, .lower 1 7 11, .upper 1 7 12, .lower 1 7 12, .upper 1 7 13, .lower 1 7 13, .upper 1 7 14, .lower 1 7 14, .upper 1 7 15] rfl
private def atomBlock812to842 : Segment Atom := Segment.join 30 atomBlock812to827 atomBlock827to842 rfl
private def atomBlock782to842 : Segment Atom := Segment.join 60 atomBlock782to812 atomBlock812to842 rfl
private def atomBlock722to842 : Segment Atom := Segment.join 120 atomBlock722to782 atomBlock782to842 rfl
private def atomBlock842to857 : Segment Atom := Segment.leaf 15 [.lower 1 7 15, .upper 1 8 9, .lower 1 8 9, .upper 1 8 10, .lower 1 8 10, .upper 1 8 11, .lower 1 8 11, .upper 1 8 12, .lower 1 8 12, .upper 1 8 13, .lower 1 8 13, .upper 1 8 14, .lower 1 8 14, .upper 1 8 15, .lower 1 8 15] rfl
private def atomBlock857to872 : Segment Atom := Segment.leaf 15 [.upper 1 9 10, .lower 1 9 10, .upper 1 9 11, .lower 1 9 11, .upper 1 9 12, .lower 1 9 12, .upper 1 9 13, .lower 1 9 13, .upper 1 9 14, .lower 1 9 14, .upper 1 9 15, .lower 1 9 15, .upper 1 10 11, .lower 1 10 11, .upper 1 10 12] rfl
private def atomBlock842to872 : Segment Atom := Segment.join 30 atomBlock842to857 atomBlock857to872 rfl
private def atomBlock872to887 : Segment Atom := Segment.leaf 15 [.lower 1 10 12, .upper 1 10 13, .lower 1 10 13, .upper 1 10 14, .lower 1 10 14, .upper 1 10 15, .lower 1 10 15, .upper 1 11 12, .lower 1 11 12, .upper 1 11 13, .lower 1 11 13, .upper 1 11 14, .lower 1 11 14, .upper 1 11 15, .lower 1 11 15] rfl
private def atomBlock887to902 : Segment Atom := Segment.leaf 15 [.upper 1 12 13, .lower 1 12 13, .upper 1 12 14, .lower 1 12 14, .upper 1 12 15, .lower 1 12 15, .upper 1 13 14, .lower 1 13 14, .upper 1 13 15, .lower 1 13 15, .upper 1 14 15, .lower 1 14 15, .upper 2 4 5, .lower 2 4 5, .upper 2 4 6] rfl
private def atomBlock872to902 : Segment Atom := Segment.join 30 atomBlock872to887 atomBlock887to902 rfl
private def atomBlock842to902 : Segment Atom := Segment.join 60 atomBlock842to872 atomBlock872to902 rfl
private def atomBlock902to917 : Segment Atom := Segment.leaf 15 [.lower 2 4 6, .upper 2 4 7, .lower 2 4 7, .upper 2 4 8, .lower 2 4 8, .upper 2 4 9, .lower 2 4 9, .upper 2 4 10, .lower 2 4 10, .upper 2 4 11, .lower 2 4 11, .upper 2 4 12, .lower 2 4 12, .upper 2 4 13, .lower 2 4 13] rfl
private def atomBlock917to932 : Segment Atom := Segment.leaf 15 [.upper 2 4 14, .lower 2 4 14, .upper 2 4 15, .lower 2 4 15, .upper 2 5 6, .lower 2 5 6, .upper 2 5 7, .lower 2 5 7, .upper 2 5 8, .lower 2 5 8, .upper 2 5 9, .lower 2 5 9, .upper 2 5 10, .lower 2 5 10, .upper 2 5 11] rfl
private def atomBlock902to932 : Segment Atom := Segment.join 30 atomBlock902to917 atomBlock917to932 rfl
private def atomBlock932to947 : Segment Atom := Segment.leaf 15 [.lower 2 5 11, .upper 2 5 12, .lower 2 5 12, .upper 2 5 13, .lower 2 5 13, .upper 2 5 14, .lower 2 5 14, .upper 2 5 15, .lower 2 5 15, .upper 2 6 7, .lower 2 6 7, .upper 2 6 8, .lower 2 6 8, .upper 2 6 9, .lower 2 6 9] rfl
private def atomBlock947to963 : Segment Atom := Segment.leaf 16 [.upper 2 6 10, .lower 2 6 10, .upper 2 6 11, .lower 2 6 11, .upper 2 6 12, .lower 2 6 12, .upper 2 6 13, .lower 2 6 13, .upper 2 6 14, .lower 2 6 14, .upper 2 6 15, .lower 2 6 15, .upper 2 7 8, .lower 2 7 8, .upper 2 7 9, .lower 2 7 9] rfl
private def atomBlock932to963 : Segment Atom := Segment.join 31 atomBlock932to947 atomBlock947to963 rfl
private def atomBlock902to963 : Segment Atom := Segment.join 61 atomBlock902to932 atomBlock932to963 rfl
private def atomBlock842to963 : Segment Atom := Segment.join 121 atomBlock842to902 atomBlock902to963 rfl
private def atomBlock722to963 : Segment Atom := Segment.join 241 atomBlock722to842 atomBlock842to963 rfl
private def atomBlock481to963 : Segment Atom := Segment.join 482 atomBlock481to722 atomBlock722to963 rfl
private def atomBlock0to963 : Segment Atom := Segment.join 963 atomBlock0to481 atomBlock481to963 rfl
private def atomBlock963to978 : Segment Atom := Segment.leaf 15 [.upper 2 7 10, .lower 2 7 10, .upper 2 7 11, .lower 2 7 11, .upper 2 7 12, .lower 2 7 12, .upper 2 7 13, .lower 2 7 13, .upper 2 7 14, .lower 2 7 14, .upper 2 7 15, .lower 2 7 15, .upper 2 8 9, .lower 2 8 9, .upper 2 8 10] rfl
private def atomBlock978to993 : Segment Atom := Segment.leaf 15 [.lower 2 8 10, .upper 2 8 11, .lower 2 8 11, .upper 2 8 12, .lower 2 8 12, .upper 2 8 13, .lower 2 8 13, .upper 2 8 14, .lower 2 8 14, .upper 2 8 15, .lower 2 8 15, .upper 2 9 10, .lower 2 9 10, .upper 2 9 11, .lower 2 9 11] rfl
private def atomBlock963to993 : Segment Atom := Segment.join 30 atomBlock963to978 atomBlock978to993 rfl
private def atomBlock993to1008 : Segment Atom := Segment.leaf 15 [.upper 2 9 12, .lower 2 9 12, .upper 2 9 13, .lower 2 9 13, .upper 2 9 14, .lower 2 9 14, .upper 2 9 15, .lower 2 9 15, .upper 2 10 11, .lower 2 10 11, .upper 2 10 12, .lower 2 10 12, .upper 2 10 13, .lower 2 10 13, .upper 2 10 14] rfl
private def atomBlock1008to1023 : Segment Atom := Segment.leaf 15 [.lower 2 10 14, .upper 2 10 15, .lower 2 10 15, .upper 2 11 12, .lower 2 11 12, .upper 2 11 13, .lower 2 11 13, .upper 2 11 14, .lower 2 11 14, .upper 2 11 15, .lower 2 11 15, .upper 2 12 13, .lower 2 12 13, .upper 2 12 14, .lower 2 12 14] rfl
private def atomBlock993to1023 : Segment Atom := Segment.join 30 atomBlock993to1008 atomBlock1008to1023 rfl
private def atomBlock963to1023 : Segment Atom := Segment.join 60 atomBlock963to993 atomBlock993to1023 rfl
private def atomBlock1023to1038 : Segment Atom := Segment.leaf 15 [.upper 2 12 15, .lower 2 12 15, .upper 2 13 14, .lower 2 13 14, .upper 2 13 15, .lower 2 13 15, .upper 2 14 15, .lower 2 14 15, .upper 3 5 6, .lower 3 5 6, .upper 3 5 7, .lower 3 5 7, .upper 3 5 8, .lower 3 5 8, .upper 3 5 9] rfl
private def atomBlock1038to1053 : Segment Atom := Segment.leaf 15 [.lower 3 5 9, .upper 3 5 10, .lower 3 5 10, .upper 3 5 11, .lower 3 5 11, .upper 3 5 12, .lower 3 5 12, .upper 3 5 13, .lower 3 5 13, .upper 3 5 14, .lower 3 5 14, .upper 3 5 15, .lower 3 5 15, .upper 3 6 7, .lower 3 6 7] rfl
private def atomBlock1023to1053 : Segment Atom := Segment.join 30 atomBlock1023to1038 atomBlock1038to1053 rfl
private def atomBlock1053to1068 : Segment Atom := Segment.leaf 15 [.upper 3 6 8, .lower 3 6 8, .upper 3 6 9, .lower 3 6 9, .upper 3 6 10, .lower 3 6 10, .upper 3 6 11, .lower 3 6 11, .upper 3 6 12, .lower 3 6 12, .upper 3 6 13, .lower 3 6 13, .upper 3 6 14, .lower 3 6 14, .upper 3 6 15] rfl
private def atomBlock1068to1083 : Segment Atom := Segment.leaf 15 [.lower 3 6 15, .upper 3 7 8, .lower 3 7 8, .upper 3 7 9, .lower 3 7 9, .upper 3 7 10, .lower 3 7 10, .upper 3 7 11, .lower 3 7 11, .upper 3 7 12, .lower 3 7 12, .upper 3 7 13, .lower 3 7 13, .upper 3 7 14, .lower 3 7 14] rfl
private def atomBlock1053to1083 : Segment Atom := Segment.join 30 atomBlock1053to1068 atomBlock1068to1083 rfl
private def atomBlock1023to1083 : Segment Atom := Segment.join 60 atomBlock1023to1053 atomBlock1053to1083 rfl
private def atomBlock963to1083 : Segment Atom := Segment.join 120 atomBlock963to1023 atomBlock1023to1083 rfl
private def atomBlock1083to1098 : Segment Atom := Segment.leaf 15 [.upper 3 7 15, .lower 3 7 15, .upper 3 8 9, .lower 3 8 9, .upper 3 8 10, .lower 3 8 10, .upper 3 8 11, .lower 3 8 11, .upper 3 8 12, .lower 3 8 12, .upper 3 8 13, .lower 3 8 13, .upper 3 8 14, .lower 3 8 14, .upper 3 8 15] rfl
private def atomBlock1098to1113 : Segment Atom := Segment.leaf 15 [.lower 3 8 15, .upper 3 9 10, .lower 3 9 10, .upper 3 9 11, .lower 3 9 11, .upper 3 9 12, .lower 3 9 12, .upper 3 9 13, .lower 3 9 13, .upper 3 9 14, .lower 3 9 14, .upper 3 9 15, .lower 3 9 15, .upper 3 10 11, .lower 3 10 11] rfl
private def atomBlock1083to1113 : Segment Atom := Segment.join 30 atomBlock1083to1098 atomBlock1098to1113 rfl
private def atomBlock1113to1128 : Segment Atom := Segment.leaf 15 [.upper 3 10 12, .lower 3 10 12, .upper 3 10 13, .lower 3 10 13, .upper 3 10 14, .lower 3 10 14, .upper 3 10 15, .lower 3 10 15, .upper 3 11 12, .lower 3 11 12, .upper 3 11 13, .lower 3 11 13, .upper 3 11 14, .lower 3 11 14, .upper 3 11 15] rfl
private def atomBlock1128to1143 : Segment Atom := Segment.leaf 15 [.lower 3 11 15, .upper 3 12 13, .lower 3 12 13, .upper 3 12 14, .lower 3 12 14, .upper 3 12 15, .lower 3 12 15, .upper 3 13 14, .lower 3 13 14, .upper 3 13 15, .lower 3 13 15, .upper 3 14 15, .lower 3 14 15, .upper 4 6 7, .lower 4 6 7] rfl
private def atomBlock1113to1143 : Segment Atom := Segment.join 30 atomBlock1113to1128 atomBlock1128to1143 rfl
private def atomBlock1083to1143 : Segment Atom := Segment.join 60 atomBlock1083to1113 atomBlock1113to1143 rfl
private def atomBlock1143to1158 : Segment Atom := Segment.leaf 15 [.upper 4 6 8, .lower 4 6 8, .upper 4 6 9, .lower 4 6 9, .upper 4 6 10, .lower 4 6 10, .upper 4 6 11, .lower 4 6 11, .upper 4 6 12, .lower 4 6 12, .upper 4 6 13, .lower 4 6 13, .upper 4 6 14, .lower 4 6 14, .upper 4 6 15] rfl
private def atomBlock1158to1173 : Segment Atom := Segment.leaf 15 [.lower 4 6 15, .upper 4 7 8, .lower 4 7 8, .upper 4 7 9, .lower 4 7 9, .upper 4 7 10, .lower 4 7 10, .upper 4 7 11, .lower 4 7 11, .upper 4 7 12, .lower 4 7 12, .upper 4 7 13, .lower 4 7 13, .upper 4 7 14, .lower 4 7 14] rfl
private def atomBlock1143to1173 : Segment Atom := Segment.join 30 atomBlock1143to1158 atomBlock1158to1173 rfl
private def atomBlock1173to1188 : Segment Atom := Segment.leaf 15 [.upper 4 7 15, .lower 4 7 15, .upper 4 8 9, .lower 4 8 9, .upper 4 8 10, .lower 4 8 10, .upper 4 8 11, .lower 4 8 11, .upper 4 8 12, .lower 4 8 12, .upper 4 8 13, .lower 4 8 13, .upper 4 8 14, .lower 4 8 14, .upper 4 8 15] rfl
private def atomBlock1188to1203 : Segment Atom := Segment.leaf 15 [.lower 4 8 15, .upper 4 9 10, .lower 4 9 10, .upper 4 9 11, .lower 4 9 11, .upper 4 9 12, .lower 4 9 12, .upper 4 9 13, .lower 4 9 13, .upper 4 9 14, .lower 4 9 14, .upper 4 9 15, .lower 4 9 15, .upper 4 10 11, .lower 4 10 11] rfl
private def atomBlock1173to1203 : Segment Atom := Segment.join 30 atomBlock1173to1188 atomBlock1188to1203 rfl
private def atomBlock1143to1203 : Segment Atom := Segment.join 60 atomBlock1143to1173 atomBlock1173to1203 rfl
private def atomBlock1083to1203 : Segment Atom := Segment.join 120 atomBlock1083to1143 atomBlock1143to1203 rfl
private def atomBlock963to1203 : Segment Atom := Segment.join 240 atomBlock963to1083 atomBlock1083to1203 rfl
private def atomBlock1203to1218 : Segment Atom := Segment.leaf 15 [.upper 4 10 12, .lower 4 10 12, .upper 4 10 13, .lower 4 10 13, .upper 4 10 14, .lower 4 10 14, .upper 4 10 15, .lower 4 10 15, .upper 4 11 12, .lower 4 11 12, .upper 4 11 13, .lower 4 11 13, .upper 4 11 14, .lower 4 11 14, .upper 4 11 15] rfl
private def atomBlock1218to1233 : Segment Atom := Segment.leaf 15 [.lower 4 11 15, .upper 4 12 13, .lower 4 12 13, .upper 4 12 14, .lower 4 12 14, .upper 4 12 15, .lower 4 12 15, .upper 4 13 14, .lower 4 13 14, .upper 4 13 15, .lower 4 13 15, .upper 4 14 15, .lower 4 14 15, .upper 5 7 8, .lower 5 7 8] rfl
private def atomBlock1203to1233 : Segment Atom := Segment.join 30 atomBlock1203to1218 atomBlock1218to1233 rfl
private def atomBlock1233to1248 : Segment Atom := Segment.leaf 15 [.upper 5 7 9, .lower 5 7 9, .upper 5 7 10, .lower 5 7 10, .upper 5 7 11, .lower 5 7 11, .upper 5 7 12, .lower 5 7 12, .upper 5 7 13, .lower 5 7 13, .upper 5 7 14, .lower 5 7 14, .upper 5 7 15, .lower 5 7 15, .upper 5 8 9] rfl
private def atomBlock1248to1263 : Segment Atom := Segment.leaf 15 [.lower 5 8 9, .upper 5 8 10, .lower 5 8 10, .upper 5 8 11, .lower 5 8 11, .upper 5 8 12, .lower 5 8 12, .upper 5 8 13, .lower 5 8 13, .upper 5 8 14, .lower 5 8 14, .upper 5 8 15, .lower 5 8 15, .upper 5 9 10, .lower 5 9 10] rfl
private def atomBlock1233to1263 : Segment Atom := Segment.join 30 atomBlock1233to1248 atomBlock1248to1263 rfl
private def atomBlock1203to1263 : Segment Atom := Segment.join 60 atomBlock1203to1233 atomBlock1233to1263 rfl
private def atomBlock1263to1278 : Segment Atom := Segment.leaf 15 [.upper 5 9 11, .lower 5 9 11, .upper 5 9 12, .lower 5 9 12, .upper 5 9 13, .lower 5 9 13, .upper 5 9 14, .lower 5 9 14, .upper 5 9 15, .lower 5 9 15, .upper 5 10 11, .lower 5 10 11, .upper 5 10 12, .lower 5 10 12, .upper 5 10 13] rfl
private def atomBlock1278to1293 : Segment Atom := Segment.leaf 15 [.lower 5 10 13, .upper 5 10 14, .lower 5 10 14, .upper 5 10 15, .lower 5 10 15, .upper 5 11 12, .lower 5 11 12, .upper 5 11 13, .lower 5 11 13, .upper 5 11 14, .lower 5 11 14, .upper 5 11 15, .lower 5 11 15, .upper 5 12 13, .lower 5 12 13] rfl
private def atomBlock1263to1293 : Segment Atom := Segment.join 30 atomBlock1263to1278 atomBlock1278to1293 rfl
private def atomBlock1293to1308 : Segment Atom := Segment.leaf 15 [.upper 5 12 14, .lower 5 12 14, .upper 5 12 15, .lower 5 12 15, .upper 5 13 14, .lower 5 13 14, .upper 5 13 15, .lower 5 13 15, .upper 5 14 15, .lower 5 14 15, .upper 6 8 9, .lower 6 8 9, .upper 6 8 10, .lower 6 8 10, .upper 6 8 11] rfl
private def atomBlock1308to1323 : Segment Atom := Segment.leaf 15 [.lower 6 8 11, .upper 6 8 12, .lower 6 8 12, .upper 6 8 13, .lower 6 8 13, .upper 6 8 14, .lower 6 8 14, .upper 6 8 15, .lower 6 8 15, .upper 6 9 10, .lower 6 9 10, .upper 6 9 11, .lower 6 9 11, .upper 6 9 12, .lower 6 9 12] rfl
private def atomBlock1293to1323 : Segment Atom := Segment.join 30 atomBlock1293to1308 atomBlock1308to1323 rfl
private def atomBlock1263to1323 : Segment Atom := Segment.join 60 atomBlock1263to1293 atomBlock1293to1323 rfl
private def atomBlock1203to1323 : Segment Atom := Segment.join 120 atomBlock1203to1263 atomBlock1263to1323 rfl
private def atomBlock1323to1338 : Segment Atom := Segment.leaf 15 [.upper 6 9 13, .lower 6 9 13, .upper 6 9 14, .lower 6 9 14, .upper 6 9 15, .lower 6 9 15, .upper 6 10 11, .lower 6 10 11, .upper 6 10 12, .lower 6 10 12, .upper 6 10 13, .lower 6 10 13, .upper 6 10 14, .lower 6 10 14, .upper 6 10 15] rfl
private def atomBlock1338to1353 : Segment Atom := Segment.leaf 15 [.lower 6 10 15, .upper 6 11 12, .lower 6 11 12, .upper 6 11 13, .lower 6 11 13, .upper 6 11 14, .lower 6 11 14, .upper 6 11 15, .lower 6 11 15, .upper 6 12 13, .lower 6 12 13, .upper 6 12 14, .lower 6 12 14, .upper 6 12 15, .lower 6 12 15] rfl
private def atomBlock1323to1353 : Segment Atom := Segment.join 30 atomBlock1323to1338 atomBlock1338to1353 rfl
private def atomBlock1353to1368 : Segment Atom := Segment.leaf 15 [.upper 6 13 14, .lower 6 13 14, .upper 6 13 15, .lower 6 13 15, .upper 6 14 15, .lower 6 14 15, .upper 7 9 10, .lower 7 9 10, .upper 7 9 11, .lower 7 9 11, .upper 7 9 12, .lower 7 9 12, .upper 7 9 13, .lower 7 9 13, .upper 7 9 14] rfl
private def atomBlock1368to1383 : Segment Atom := Segment.leaf 15 [.lower 7 9 14, .upper 7 9 15, .lower 7 9 15, .upper 7 10 11, .lower 7 10 11, .upper 7 10 12, .lower 7 10 12, .upper 7 10 13, .lower 7 10 13, .upper 7 10 14, .lower 7 10 14, .upper 7 10 15, .lower 7 10 15, .upper 7 11 12, .lower 7 11 12] rfl
private def atomBlock1353to1383 : Segment Atom := Segment.join 30 atomBlock1353to1368 atomBlock1368to1383 rfl
private def atomBlock1323to1383 : Segment Atom := Segment.join 60 atomBlock1323to1353 atomBlock1353to1383 rfl
private def atomBlock1383to1398 : Segment Atom := Segment.leaf 15 [.upper 7 11 13, .lower 7 11 13, .upper 7 11 14, .lower 7 11 14, .upper 7 11 15, .lower 7 11 15, .upper 7 12 13, .lower 7 12 13, .upper 7 12 14, .lower 7 12 14, .upper 7 12 15, .lower 7 12 15, .upper 7 13 14, .lower 7 13 14, .upper 7 13 15] rfl
private def atomBlock1398to1413 : Segment Atom := Segment.leaf 15 [.lower 7 13 15, .upper 7 14 15, .lower 7 14 15, .upper 8 10 11, .lower 8 10 11, .upper 8 10 12, .lower 8 10 12, .upper 8 10 13, .lower 8 10 13, .upper 8 10 14, .lower 8 10 14, .upper 8 10 15, .lower 8 10 15, .upper 8 11 12, .lower 8 11 12] rfl
private def atomBlock1383to1413 : Segment Atom := Segment.join 30 atomBlock1383to1398 atomBlock1398to1413 rfl
private def atomBlock1413to1428 : Segment Atom := Segment.leaf 15 [.upper 8 11 13, .lower 8 11 13, .upper 8 11 14, .lower 8 11 14, .upper 8 11 15, .lower 8 11 15, .upper 8 12 13, .lower 8 12 13, .upper 8 12 14, .lower 8 12 14, .upper 8 12 15, .lower 8 12 15, .upper 8 13 14, .lower 8 13 14, .upper 8 13 15] rfl
private def atomBlock1428to1444 : Segment Atom := Segment.leaf 16 [.lower 8 13 15, .upper 8 14 15, .lower 8 14 15, .upper 9 11 12, .lower 9 11 12, .upper 9 11 13, .lower 9 11 13, .upper 9 11 14, .lower 9 11 14, .upper 9 11 15, .lower 9 11 15, .upper 9 12 13, .lower 9 12 13, .upper 9 12 14, .lower 9 12 14, .upper 9 12 15] rfl
private def atomBlock1413to1444 : Segment Atom := Segment.join 31 atomBlock1413to1428 atomBlock1428to1444 rfl
private def atomBlock1383to1444 : Segment Atom := Segment.join 61 atomBlock1383to1413 atomBlock1413to1444 rfl
private def atomBlock1323to1444 : Segment Atom := Segment.join 121 atomBlock1323to1383 atomBlock1383to1444 rfl
private def atomBlock1203to1444 : Segment Atom := Segment.join 241 atomBlock1203to1323 atomBlock1323to1444 rfl
private def atomBlock963to1444 : Segment Atom := Segment.join 481 atomBlock963to1203 atomBlock1203to1444 rfl
private def atomBlock1444to1459 : Segment Atom := Segment.leaf 15 [.lower 9 12 15, .upper 9 13 14, .lower 9 13 14, .upper 9 13 15, .lower 9 13 15, .upper 9 14 15, .lower 9 14 15, .upper 10 12 13, .lower 10 12 13, .upper 10 12 14, .lower 10 12 14, .upper 10 12 15, .lower 10 12 15, .upper 10 13 14, .lower 10 13 14] rfl
private def atomBlock1459to1474 : Segment Atom := Segment.leaf 15 [.upper 10 13 15, .lower 10 13 15, .upper 10 14 15, .lower 10 14 15, .upper 11 13 14, .lower 11 13 14, .upper 11 13 15, .lower 11 13 15, .upper 11 14 15, .lower 11 14 15, .upper 12 14 15, .lower 12 14 15, .endpoint 0 3, .five 0 3 4, .five 0 3 5] rfl
private def atomBlock1444to1474 : Segment Atom := Segment.join 30 atomBlock1444to1459 atomBlock1459to1474 rfl
private def atomBlock1474to1489 : Segment Atom := Segment.leaf 15 [.five 0 3 6, .five 0 3 7, .five 0 3 8, .five 0 3 9, .five 0 3 10, .five 0 3 11, .five 0 3 12, .five 0 3 13, .five 0 3 14, .five 0 3 15, .endpoint 0 4, .five 0 4 5, .five 0 4 6, .five 0 4 7, .five 0 4 8] rfl
private def atomBlock1489to1504 : Segment Atom := Segment.leaf 15 [.five 0 4 9, .five 0 4 10, .five 0 4 11, .five 0 4 12, .five 0 4 13, .five 0 4 14, .five 0 4 15, .endpoint 0 5, .five 0 5 6, .five 0 5 7, .five 0 5 8, .five 0 5 9, .five 0 5 10, .five 0 5 11, .five 0 5 12] rfl
private def atomBlock1474to1504 : Segment Atom := Segment.join 30 atomBlock1474to1489 atomBlock1489to1504 rfl
private def atomBlock1444to1504 : Segment Atom := Segment.join 60 atomBlock1444to1474 atomBlock1474to1504 rfl
private def atomBlock1504to1519 : Segment Atom := Segment.leaf 15 [.five 0 5 13, .five 0 5 14, .five 0 5 15, .endpoint 0 6, .five 0 6 7, .five 0 6 8, .five 0 6 9, .five 0 6 10, .five 0 6 11, .five 0 6 12, .five 0 6 13, .five 0 6 14, .five 0 6 15, .endpoint 0 7, .five 0 7 8] rfl
private def atomBlock1519to1534 : Segment Atom := Segment.leaf 15 [.five 0 7 9, .five 0 7 10, .five 0 7 11, .five 0 7 12, .five 0 7 13, .five 0 7 14, .five 0 7 15, .endpoint 0 8, .five 0 8 9, .five 0 8 10, .five 0 8 11, .five 0 8 12, .five 0 8 13, .five 0 8 14, .five 0 8 15] rfl
private def atomBlock1504to1534 : Segment Atom := Segment.join 30 atomBlock1504to1519 atomBlock1519to1534 rfl
private def atomBlock1534to1549 : Segment Atom := Segment.leaf 15 [.endpoint 0 9, .five 0 9 10, .five 0 9 11, .five 0 9 12, .five 0 9 13, .five 0 9 14, .five 0 9 15, .endpoint 0 10, .five 0 10 11, .five 0 10 12, .five 0 10 13, .five 0 10 14, .five 0 10 15, .endpoint 0 11, .five 0 11 12] rfl
private def atomBlock1549to1564 : Segment Atom := Segment.leaf 15 [.five 0 11 13, .five 0 11 14, .five 0 11 15, .endpoint 0 12, .five 0 12 13, .five 0 12 14, .five 0 12 15, .endpoint 0 13, .five 0 13 14, .five 0 13 15, .endpoint 0 14, .five 0 14 15, .endpoint 0 15, .endpoint 1 4, .five 1 4 5] rfl
private def atomBlock1534to1564 : Segment Atom := Segment.join 30 atomBlock1534to1549 atomBlock1549to1564 rfl
private def atomBlock1504to1564 : Segment Atom := Segment.join 60 atomBlock1504to1534 atomBlock1534to1564 rfl
private def atomBlock1444to1564 : Segment Atom := Segment.join 120 atomBlock1444to1504 atomBlock1504to1564 rfl
private def atomBlock1564to1579 : Segment Atom := Segment.leaf 15 [.five 1 4 6, .five 1 4 7, .five 1 4 8, .five 1 4 9, .five 1 4 10, .five 1 4 11, .five 1 4 12, .five 1 4 13, .five 1 4 14, .five 1 4 15, .endpoint 1 5, .five 1 5 6, .five 1 5 7, .five 1 5 8, .five 1 5 9] rfl
private def atomBlock1579to1594 : Segment Atom := Segment.leaf 15 [.five 1 5 10, .five 1 5 11, .five 1 5 12, .five 1 5 13, .five 1 5 14, .five 1 5 15, .endpoint 1 6, .five 1 6 7, .five 1 6 8, .five 1 6 9, .five 1 6 10, .five 1 6 11, .five 1 6 12, .five 1 6 13, .five 1 6 14] rfl
private def atomBlock1564to1594 : Segment Atom := Segment.join 30 atomBlock1564to1579 atomBlock1579to1594 rfl
private def atomBlock1594to1609 : Segment Atom := Segment.leaf 15 [.five 1 6 15, .endpoint 1 7, .five 1 7 8, .five 1 7 9, .five 1 7 10, .five 1 7 11, .five 1 7 12, .five 1 7 13, .five 1 7 14, .five 1 7 15, .endpoint 1 8, .five 1 8 9, .five 1 8 10, .five 1 8 11, .five 1 8 12] rfl
private def atomBlock1609to1624 : Segment Atom := Segment.leaf 15 [.five 1 8 13, .five 1 8 14, .five 1 8 15, .endpoint 1 9, .five 1 9 10, .five 1 9 11, .five 1 9 12, .five 1 9 13, .five 1 9 14, .five 1 9 15, .endpoint 1 10, .five 1 10 11, .five 1 10 12, .five 1 10 13, .five 1 10 14] rfl
private def atomBlock1594to1624 : Segment Atom := Segment.join 30 atomBlock1594to1609 atomBlock1609to1624 rfl
private def atomBlock1564to1624 : Segment Atom := Segment.join 60 atomBlock1564to1594 atomBlock1594to1624 rfl
private def atomBlock1624to1639 : Segment Atom := Segment.leaf 15 [.five 1 10 15, .endpoint 1 11, .five 1 11 12, .five 1 11 13, .five 1 11 14, .five 1 11 15, .endpoint 1 12, .five 1 12 13, .five 1 12 14, .five 1 12 15, .endpoint 1 13, .five 1 13 14, .five 1 13 15, .endpoint 1 14, .five 1 14 15] rfl
private def atomBlock1639to1654 : Segment Atom := Segment.leaf 15 [.endpoint 1 15, .endpoint 2 5, .five 2 5 6, .five 2 5 7, .five 2 5 8, .five 2 5 9, .five 2 5 10, .five 2 5 11, .five 2 5 12, .five 2 5 13, .five 2 5 14, .five 2 5 15, .endpoint 2 6, .five 2 6 7, .five 2 6 8] rfl
private def atomBlock1624to1654 : Segment Atom := Segment.join 30 atomBlock1624to1639 atomBlock1639to1654 rfl
private def atomBlock1654to1669 : Segment Atom := Segment.leaf 15 [.five 2 6 9, .five 2 6 10, .five 2 6 11, .five 2 6 12, .five 2 6 13, .five 2 6 14, .five 2 6 15, .endpoint 2 7, .five 2 7 8, .five 2 7 9, .five 2 7 10, .five 2 7 11, .five 2 7 12, .five 2 7 13, .five 2 7 14] rfl
private def atomBlock1669to1685 : Segment Atom := Segment.leaf 16 [.five 2 7 15, .endpoint 2 8, .five 2 8 9, .five 2 8 10, .five 2 8 11, .five 2 8 12, .five 2 8 13, .five 2 8 14, .five 2 8 15, .endpoint 2 9, .five 2 9 10, .five 2 9 11, .five 2 9 12, .five 2 9 13, .five 2 9 14, .five 2 9 15] rfl
private def atomBlock1654to1685 : Segment Atom := Segment.join 31 atomBlock1654to1669 atomBlock1669to1685 rfl
private def atomBlock1624to1685 : Segment Atom := Segment.join 61 atomBlock1624to1654 atomBlock1654to1685 rfl
private def atomBlock1564to1685 : Segment Atom := Segment.join 121 atomBlock1564to1624 atomBlock1624to1685 rfl
private def atomBlock1444to1685 : Segment Atom := Segment.join 241 atomBlock1444to1564 atomBlock1564to1685 rfl
private def atomBlock1685to1700 : Segment Atom := Segment.leaf 15 [.endpoint 2 10, .five 2 10 11, .five 2 10 12, .five 2 10 13, .five 2 10 14, .five 2 10 15, .endpoint 2 11, .five 2 11 12, .five 2 11 13, .five 2 11 14, .five 2 11 15, .endpoint 2 12, .five 2 12 13, .five 2 12 14, .five 2 12 15] rfl
private def atomBlock1700to1715 : Segment Atom := Segment.leaf 15 [.endpoint 2 13, .five 2 13 14, .five 2 13 15, .endpoint 2 14, .five 2 14 15, .endpoint 2 15, .endpoint 3 6, .five 3 6 7, .five 3 6 8, .five 3 6 9, .five 3 6 10, .five 3 6 11, .five 3 6 12, .five 3 6 13, .five 3 6 14] rfl
private def atomBlock1685to1715 : Segment Atom := Segment.join 30 atomBlock1685to1700 atomBlock1700to1715 rfl
private def atomBlock1715to1730 : Segment Atom := Segment.leaf 15 [.five 3 6 15, .endpoint 3 7, .five 3 7 8, .five 3 7 9, .five 3 7 10, .five 3 7 11, .five 3 7 12, .five 3 7 13, .five 3 7 14, .five 3 7 15, .endpoint 3 8, .five 3 8 9, .five 3 8 10, .five 3 8 11, .five 3 8 12] rfl
private def atomBlock1730to1745 : Segment Atom := Segment.leaf 15 [.five 3 8 13, .five 3 8 14, .five 3 8 15, .endpoint 3 9, .five 3 9 10, .five 3 9 11, .five 3 9 12, .five 3 9 13, .five 3 9 14, .five 3 9 15, .endpoint 3 10, .five 3 10 11, .five 3 10 12, .five 3 10 13, .five 3 10 14] rfl
private def atomBlock1715to1745 : Segment Atom := Segment.join 30 atomBlock1715to1730 atomBlock1730to1745 rfl
private def atomBlock1685to1745 : Segment Atom := Segment.join 60 atomBlock1685to1715 atomBlock1715to1745 rfl
private def atomBlock1745to1760 : Segment Atom := Segment.leaf 15 [.five 3 10 15, .endpoint 3 11, .five 3 11 12, .five 3 11 13, .five 3 11 14, .five 3 11 15, .endpoint 3 12, .five 3 12 13, .five 3 12 14, .five 3 12 15, .endpoint 3 13, .five 3 13 14, .five 3 13 15, .endpoint 3 14, .five 3 14 15] rfl
private def atomBlock1760to1775 : Segment Atom := Segment.leaf 15 [.endpoint 3 15, .endpoint 4 7, .five 4 7 8, .five 4 7 9, .five 4 7 10, .five 4 7 11, .five 4 7 12, .five 4 7 13, .five 4 7 14, .five 4 7 15, .endpoint 4 8, .five 4 8 9, .five 4 8 10, .five 4 8 11, .five 4 8 12] rfl
private def atomBlock1745to1775 : Segment Atom := Segment.join 30 atomBlock1745to1760 atomBlock1760to1775 rfl
private def atomBlock1775to1790 : Segment Atom := Segment.leaf 15 [.five 4 8 13, .five 4 8 14, .five 4 8 15, .endpoint 4 9, .five 4 9 10, .five 4 9 11, .five 4 9 12, .five 4 9 13, .five 4 9 14, .five 4 9 15, .endpoint 4 10, .five 4 10 11, .five 4 10 12, .five 4 10 13, .five 4 10 14] rfl
private def atomBlock1790to1805 : Segment Atom := Segment.leaf 15 [.five 4 10 15, .endpoint 4 11, .five 4 11 12, .five 4 11 13, .five 4 11 14, .five 4 11 15, .endpoint 4 12, .five 4 12 13, .five 4 12 14, .five 4 12 15, .endpoint 4 13, .five 4 13 14, .five 4 13 15, .endpoint 4 14, .five 4 14 15] rfl
private def atomBlock1775to1805 : Segment Atom := Segment.join 30 atomBlock1775to1790 atomBlock1790to1805 rfl
private def atomBlock1745to1805 : Segment Atom := Segment.join 60 atomBlock1745to1775 atomBlock1775to1805 rfl
private def atomBlock1685to1805 : Segment Atom := Segment.join 120 atomBlock1685to1745 atomBlock1745to1805 rfl
private def atomBlock1805to1820 : Segment Atom := Segment.leaf 15 [.endpoint 4 15, .endpoint 5 8, .five 5 8 9, .five 5 8 10, .five 5 8 11, .five 5 8 12, .five 5 8 13, .five 5 8 14, .five 5 8 15, .endpoint 5 9, .five 5 9 10, .five 5 9 11, .five 5 9 12, .five 5 9 13, .five 5 9 14] rfl
private def atomBlock1820to1835 : Segment Atom := Segment.leaf 15 [.five 5 9 15, .endpoint 5 10, .five 5 10 11, .five 5 10 12, .five 5 10 13, .five 5 10 14, .five 5 10 15, .endpoint 5 11, .five 5 11 12, .five 5 11 13, .five 5 11 14, .five 5 11 15, .endpoint 5 12, .five 5 12 13, .five 5 12 14] rfl
private def atomBlock1805to1835 : Segment Atom := Segment.join 30 atomBlock1805to1820 atomBlock1820to1835 rfl
private def atomBlock1835to1850 : Segment Atom := Segment.leaf 15 [.five 5 12 15, .endpoint 5 13, .five 5 13 14, .five 5 13 15, .endpoint 5 14, .five 5 14 15, .endpoint 5 15, .endpoint 6 9, .five 6 9 10, .five 6 9 11, .five 6 9 12, .five 6 9 13, .five 6 9 14, .five 6 9 15, .endpoint 6 10] rfl
private def atomBlock1850to1865 : Segment Atom := Segment.leaf 15 [.five 6 10 11, .five 6 10 12, .five 6 10 13, .five 6 10 14, .five 6 10 15, .endpoint 6 11, .five 6 11 12, .five 6 11 13, .five 6 11 14, .five 6 11 15, .endpoint 6 12, .five 6 12 13, .five 6 12 14, .five 6 12 15, .endpoint 6 13] rfl
private def atomBlock1835to1865 : Segment Atom := Segment.join 30 atomBlock1835to1850 atomBlock1850to1865 rfl
private def atomBlock1805to1865 : Segment Atom := Segment.join 60 atomBlock1805to1835 atomBlock1835to1865 rfl
private def atomBlock1865to1880 : Segment Atom := Segment.leaf 15 [.five 6 13 14, .five 6 13 15, .endpoint 6 14, .five 6 14 15, .endpoint 6 15, .endpoint 7 10, .five 7 10 11, .five 7 10 12, .five 7 10 13, .five 7 10 14, .five 7 10 15, .endpoint 7 11, .five 7 11 12, .five 7 11 13, .five 7 11 14] rfl
private def atomBlock1880to1895 : Segment Atom := Segment.leaf 15 [.five 7 11 15, .endpoint 7 12, .five 7 12 13, .five 7 12 14, .five 7 12 15, .endpoint 7 13, .five 7 13 14, .five 7 13 15, .endpoint 7 14, .five 7 14 15, .endpoint 7 15, .endpoint 8 11, .five 8 11 12, .five 8 11 13, .five 8 11 14] rfl
private def atomBlock1865to1895 : Segment Atom := Segment.join 30 atomBlock1865to1880 atomBlock1880to1895 rfl
private def atomBlock1895to1910 : Segment Atom := Segment.leaf 15 [.five 8 11 15, .endpoint 8 12, .five 8 12 13, .five 8 12 14, .five 8 12 15, .endpoint 8 13, .five 8 13 14, .five 8 13 15, .endpoint 8 14, .five 8 14 15, .endpoint 8 15, .endpoint 9 12, .five 9 12 13, .five 9 12 14, .five 9 12 15] rfl
private def atomBlock1910to1926 : Segment Atom := Segment.leaf 16 [.endpoint 9 13, .five 9 13 14, .five 9 13 15, .endpoint 9 14, .five 9 14 15, .endpoint 9 15, .endpoint 10 13, .five 10 13 14, .five 10 13 15, .endpoint 10 14, .five 10 14 15, .endpoint 10 15, .endpoint 11 14, .five 11 14 15, .endpoint 11 15, .endpoint 12 15] rfl
private def atomBlock1895to1926 : Segment Atom := Segment.join 31 atomBlock1895to1910 atomBlock1910to1926 rfl
private def atomBlock1865to1926 : Segment Atom := Segment.join 61 atomBlock1865to1895 atomBlock1895to1926 rfl
private def atomBlock1805to1926 : Segment Atom := Segment.join 121 atomBlock1805to1865 atomBlock1865to1926 rfl
private def atomBlock1685to1926 : Segment Atom := Segment.join 241 atomBlock1685to1805 atomBlock1805to1926 rfl
private def atomBlock1444to1926 : Segment Atom := Segment.join 482 atomBlock1444to1685 atomBlock1685to1926 rfl
private def atomBlock963to1926 : Segment Atom := Segment.join 963 atomBlock963to1444 atomBlock1444to1926 rfl
private def atomBlock0to1926 : Segment Atom := Segment.join 1926 atomBlock0to963 atomBlock963to1926 rfl
def fastTab (x : Atom) : Option Atom := atomBlock0to1926.lookup x.index
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem tabRead_eq_fastTab (x : Atom) : tabRead x = fastTab x := by
  apply Eq.trans (b := atomBlock0to1926.values[x.index]?)
  · exact arrayReadOfListEq _ _ rfl _
  · exact atomBlock0to1926.lookup_eq _

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem scanPoint (P : Point → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    : ∀ p, P p
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4
  | ⟨5, _⟩ => h5
  | ⟨6, _⟩ => h6
  | ⟨7, _⟩ => h7
  | ⟨8, _⟩ => h8
  | ⟨9, _⟩ => h9
  | ⟨10, _⟩ => h10
  | ⟨11, _⟩ => h11
  | ⟨12, _⟩ => h12
  | ⟨13, _⟩ => h13
  | ⟨14, _⟩ => h14
  | ⟨15, _⟩ => h15
  | ⟨n+16, h⟩ => False.elim ((Nat.not_lt_of_ge (Nat.le_add_left 16 n)) h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt0 : ∀ d : Point, (Atom.endpoint 0 d).OK = true → fastTab (Atom.endpoint 0 d) = some (Atom.endpoint 0 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt1 : ∀ d : Point, (Atom.endpoint 1 d).OK = true → fastTab (Atom.endpoint 1 d) = some (Atom.endpoint 1 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt2 : ∀ d : Point, (Atom.endpoint 2 d).OK = true → fastTab (Atom.endpoint 2 d) = some (Atom.endpoint 2 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt3 : ∀ d : Point, (Atom.endpoint 3 d).OK = true → fastTab (Atom.endpoint 3 d) = some (Atom.endpoint 3 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt4 : ∀ d : Point, (Atom.endpoint 4 d).OK = true → fastTab (Atom.endpoint 4 d) = some (Atom.endpoint 4 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt5 : ∀ d : Point, (Atom.endpoint 5 d).OK = true → fastTab (Atom.endpoint 5 d) = some (Atom.endpoint 5 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt6 : ∀ d : Point, (Atom.endpoint 6 d).OK = true → fastTab (Atom.endpoint 6 d) = some (Atom.endpoint 6 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt7 : ∀ d : Point, (Atom.endpoint 7 d).OK = true → fastTab (Atom.endpoint 7 d) = some (Atom.endpoint 7 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt8 : ∀ d : Point, (Atom.endpoint 8 d).OK = true → fastTab (Atom.endpoint 8 d) = some (Atom.endpoint 8 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt9 : ∀ d : Point, (Atom.endpoint 9 d).OK = true → fastTab (Atom.endpoint 9 d) = some (Atom.endpoint 9 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt10 : ∀ d : Point, (Atom.endpoint 10 d).OK = true → fastTab (Atom.endpoint 10 d) = some (Atom.endpoint 10 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt11 : ∀ d : Point, (Atom.endpoint 11 d).OK = true → fastTab (Atom.endpoint 11 d) = some (Atom.endpoint 11 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt12 : ∀ d : Point, (Atom.endpoint 12 d).OK = true → fastTab (Atom.endpoint 12 d) = some (Atom.endpoint 12 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt13 : ∀ d : Point, (Atom.endpoint 13 d).OK = true → fastTab (Atom.endpoint 13 d) = some (Atom.endpoint 13 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt14 : ∀ d : Point, (Atom.endpoint 14 d).OK = true → fastTab (Atom.endpoint 14 d) = some (Atom.endpoint 14 d) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactEndpointAt15 : ∀ d : Point, (Atom.endpoint 15 d).OK = true → fastTab (Atom.endpoint 15 d) = some (Atom.endpoint 15 d) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactEndpointAll : ∀ a d : Point, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d) :=
  scanPoint (fun a => ∀ d, (Atom.endpoint a d).OK = true → fastTab (Atom.endpoint a d) = some (Atom.endpoint a d))
    compactEndpointAt0 compactEndpointAt1 compactEndpointAt2 compactEndpointAt3 compactEndpointAt4 compactEndpointAt5 compactEndpointAt6 compactEndpointAt7 compactEndpointAt8 compactEndpointAt9 compactEndpointAt10 compactEndpointAt11 compactEndpointAt12 compactEndpointAt13 compactEndpointAt14 compactEndpointAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem endpointCompactOriginal (a d : Point) (h : (Atom.endpoint a d).OK = true) : tabRead (Atom.endpoint a d) = some (Atom.endpoint a d) := (tabRead_eq_fastTab _).trans (compactEndpointAll a d h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt0 : ∀ b c : Point, (Atom.orient 0 b c).OK = true → fastTab (Atom.orient 0 b c) = some (Atom.orient 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt1 : ∀ b c : Point, (Atom.orient 1 b c).OK = true → fastTab (Atom.orient 1 b c) = some (Atom.orient 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt2 : ∀ b c : Point, (Atom.orient 2 b c).OK = true → fastTab (Atom.orient 2 b c) = some (Atom.orient 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt3 : ∀ b c : Point, (Atom.orient 3 b c).OK = true → fastTab (Atom.orient 3 b c) = some (Atom.orient 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt4 : ∀ b c : Point, (Atom.orient 4 b c).OK = true → fastTab (Atom.orient 4 b c) = some (Atom.orient 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt5 : ∀ b c : Point, (Atom.orient 5 b c).OK = true → fastTab (Atom.orient 5 b c) = some (Atom.orient 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt6 : ∀ b c : Point, (Atom.orient 6 b c).OK = true → fastTab (Atom.orient 6 b c) = some (Atom.orient 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt7 : ∀ b c : Point, (Atom.orient 7 b c).OK = true → fastTab (Atom.orient 7 b c) = some (Atom.orient 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt8 : ∀ b c : Point, (Atom.orient 8 b c).OK = true → fastTab (Atom.orient 8 b c) = some (Atom.orient 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt9 : ∀ b c : Point, (Atom.orient 9 b c).OK = true → fastTab (Atom.orient 9 b c) = some (Atom.orient 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt10 : ∀ b c : Point, (Atom.orient 10 b c).OK = true → fastTab (Atom.orient 10 b c) = some (Atom.orient 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt11 : ∀ b c : Point, (Atom.orient 11 b c).OK = true → fastTab (Atom.orient 11 b c) = some (Atom.orient 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt12 : ∀ b c : Point, (Atom.orient 12 b c).OK = true → fastTab (Atom.orient 12 b c) = some (Atom.orient 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt13 : ∀ b c : Point, (Atom.orient 13 b c).OK = true → fastTab (Atom.orient 13 b c) = some (Atom.orient 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt14 : ∀ b c : Point, (Atom.orient 14 b c).OK = true → fastTab (Atom.orient 14 b c) = some (Atom.orient 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactOrientAt15 : ∀ b c : Point, (Atom.orient 15 b c).OK = true → fastTab (Atom.orient 15 b c) = some (Atom.orient 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactOrientAll : ∀ a b c : Point, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.orient a b c).OK = true → fastTab (Atom.orient a b c) = some (Atom.orient a b c))
    compactOrientAt0 compactOrientAt1 compactOrientAt2 compactOrientAt3 compactOrientAt4 compactOrientAt5 compactOrientAt6 compactOrientAt7 compactOrientAt8 compactOrientAt9 compactOrientAt10 compactOrientAt11 compactOrientAt12 compactOrientAt13 compactOrientAt14 compactOrientAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem orientCompactOriginal (a b c : Point) (h : (Atom.orient a b c).OK = true) : tabRead (Atom.orient a b c) = some (Atom.orient a b c) := (tabRead_eq_fastTab _).trans (compactOrientAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt0 : ∀ b c : Point, (Atom.upper 0 b c).OK = true → fastTab (Atom.upper 0 b c) = some (Atom.upper 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt1 : ∀ b c : Point, (Atom.upper 1 b c).OK = true → fastTab (Atom.upper 1 b c) = some (Atom.upper 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt2 : ∀ b c : Point, (Atom.upper 2 b c).OK = true → fastTab (Atom.upper 2 b c) = some (Atom.upper 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt3 : ∀ b c : Point, (Atom.upper 3 b c).OK = true → fastTab (Atom.upper 3 b c) = some (Atom.upper 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt4 : ∀ b c : Point, (Atom.upper 4 b c).OK = true → fastTab (Atom.upper 4 b c) = some (Atom.upper 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt5 : ∀ b c : Point, (Atom.upper 5 b c).OK = true → fastTab (Atom.upper 5 b c) = some (Atom.upper 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt6 : ∀ b c : Point, (Atom.upper 6 b c).OK = true → fastTab (Atom.upper 6 b c) = some (Atom.upper 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt7 : ∀ b c : Point, (Atom.upper 7 b c).OK = true → fastTab (Atom.upper 7 b c) = some (Atom.upper 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt8 : ∀ b c : Point, (Atom.upper 8 b c).OK = true → fastTab (Atom.upper 8 b c) = some (Atom.upper 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt9 : ∀ b c : Point, (Atom.upper 9 b c).OK = true → fastTab (Atom.upper 9 b c) = some (Atom.upper 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt10 : ∀ b c : Point, (Atom.upper 10 b c).OK = true → fastTab (Atom.upper 10 b c) = some (Atom.upper 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt11 : ∀ b c : Point, (Atom.upper 11 b c).OK = true → fastTab (Atom.upper 11 b c) = some (Atom.upper 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt12 : ∀ b c : Point, (Atom.upper 12 b c).OK = true → fastTab (Atom.upper 12 b c) = some (Atom.upper 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt13 : ∀ b c : Point, (Atom.upper 13 b c).OK = true → fastTab (Atom.upper 13 b c) = some (Atom.upper 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt14 : ∀ b c : Point, (Atom.upper 14 b c).OK = true → fastTab (Atom.upper 14 b c) = some (Atom.upper 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactUpperAt15 : ∀ b c : Point, (Atom.upper 15 b c).OK = true → fastTab (Atom.upper 15 b c) = some (Atom.upper 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactUpperAll : ∀ a b c : Point, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.upper a b c).OK = true → fastTab (Atom.upper a b c) = some (Atom.upper a b c))
    compactUpperAt0 compactUpperAt1 compactUpperAt2 compactUpperAt3 compactUpperAt4 compactUpperAt5 compactUpperAt6 compactUpperAt7 compactUpperAt8 compactUpperAt9 compactUpperAt10 compactUpperAt11 compactUpperAt12 compactUpperAt13 compactUpperAt14 compactUpperAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem upperCompactOriginal (a b c : Point) (h : (Atom.upper a b c).OK = true) : tabRead (Atom.upper a b c) = some (Atom.upper a b c) := (tabRead_eq_fastTab _).trans (compactUpperAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt0 : ∀ b c : Point, (Atom.lower 0 b c).OK = true → fastTab (Atom.lower 0 b c) = some (Atom.lower 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt1 : ∀ b c : Point, (Atom.lower 1 b c).OK = true → fastTab (Atom.lower 1 b c) = some (Atom.lower 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt2 : ∀ b c : Point, (Atom.lower 2 b c).OK = true → fastTab (Atom.lower 2 b c) = some (Atom.lower 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt3 : ∀ b c : Point, (Atom.lower 3 b c).OK = true → fastTab (Atom.lower 3 b c) = some (Atom.lower 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt4 : ∀ b c : Point, (Atom.lower 4 b c).OK = true → fastTab (Atom.lower 4 b c) = some (Atom.lower 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt5 : ∀ b c : Point, (Atom.lower 5 b c).OK = true → fastTab (Atom.lower 5 b c) = some (Atom.lower 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt6 : ∀ b c : Point, (Atom.lower 6 b c).OK = true → fastTab (Atom.lower 6 b c) = some (Atom.lower 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt7 : ∀ b c : Point, (Atom.lower 7 b c).OK = true → fastTab (Atom.lower 7 b c) = some (Atom.lower 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt8 : ∀ b c : Point, (Atom.lower 8 b c).OK = true → fastTab (Atom.lower 8 b c) = some (Atom.lower 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt9 : ∀ b c : Point, (Atom.lower 9 b c).OK = true → fastTab (Atom.lower 9 b c) = some (Atom.lower 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt10 : ∀ b c : Point, (Atom.lower 10 b c).OK = true → fastTab (Atom.lower 10 b c) = some (Atom.lower 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt11 : ∀ b c : Point, (Atom.lower 11 b c).OK = true → fastTab (Atom.lower 11 b c) = some (Atom.lower 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt12 : ∀ b c : Point, (Atom.lower 12 b c).OK = true → fastTab (Atom.lower 12 b c) = some (Atom.lower 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt13 : ∀ b c : Point, (Atom.lower 13 b c).OK = true → fastTab (Atom.lower 13 b c) = some (Atom.lower 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt14 : ∀ b c : Point, (Atom.lower 14 b c).OK = true → fastTab (Atom.lower 14 b c) = some (Atom.lower 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactLowerAt15 : ∀ b c : Point, (Atom.lower 15 b c).OK = true → fastTab (Atom.lower 15 b c) = some (Atom.lower 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactLowerAll : ∀ a b c : Point, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.lower a b c).OK = true → fastTab (Atom.lower a b c) = some (Atom.lower a b c))
    compactLowerAt0 compactLowerAt1 compactLowerAt2 compactLowerAt3 compactLowerAt4 compactLowerAt5 compactLowerAt6 compactLowerAt7 compactLowerAt8 compactLowerAt9 compactLowerAt10 compactLowerAt11 compactLowerAt12 compactLowerAt13 compactLowerAt14 compactLowerAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem lowerCompactOriginal (a b c : Point) (h : (Atom.lower a b c).OK = true) : tabRead (Atom.lower a b c) = some (Atom.lower a b c) := (tabRead_eq_fastTab _).trans (compactLowerAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt0 : ∀ b c : Point, (Atom.five 0 b c).OK = true → fastTab (Atom.five 0 b c) = some (Atom.five 0 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt1 : ∀ b c : Point, (Atom.five 1 b c).OK = true → fastTab (Atom.five 1 b c) = some (Atom.five 1 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt2 : ∀ b c : Point, (Atom.five 2 b c).OK = true → fastTab (Atom.five 2 b c) = some (Atom.five 2 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt3 : ∀ b c : Point, (Atom.five 3 b c).OK = true → fastTab (Atom.five 3 b c) = some (Atom.five 3 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt4 : ∀ b c : Point, (Atom.five 4 b c).OK = true → fastTab (Atom.five 4 b c) = some (Atom.five 4 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt5 : ∀ b c : Point, (Atom.five 5 b c).OK = true → fastTab (Atom.five 5 b c) = some (Atom.five 5 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt6 : ∀ b c : Point, (Atom.five 6 b c).OK = true → fastTab (Atom.five 6 b c) = some (Atom.five 6 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt7 : ∀ b c : Point, (Atom.five 7 b c).OK = true → fastTab (Atom.five 7 b c) = some (Atom.five 7 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt8 : ∀ b c : Point, (Atom.five 8 b c).OK = true → fastTab (Atom.five 8 b c) = some (Atom.five 8 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt9 : ∀ b c : Point, (Atom.five 9 b c).OK = true → fastTab (Atom.five 9 b c) = some (Atom.five 9 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt10 : ∀ b c : Point, (Atom.five 10 b c).OK = true → fastTab (Atom.five 10 b c) = some (Atom.five 10 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt11 : ∀ b c : Point, (Atom.five 11 b c).OK = true → fastTab (Atom.five 11 b c) = some (Atom.five 11 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt12 : ∀ b c : Point, (Atom.five 12 b c).OK = true → fastTab (Atom.five 12 b c) = some (Atom.five 12 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt13 : ∀ b c : Point, (Atom.five 13 b c).OK = true → fastTab (Atom.five 13 b c) = some (Atom.five 13 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt14 : ∀ b c : Point, (Atom.five 14 b c).OK = true → fastTab (Atom.five 14 b c) = some (Atom.five 14 b c) := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem compactFiveAt15 : ∀ b c : Point, (Atom.five 15 b c).OK = true → fastTab (Atom.five 15 b c) = some (Atom.five 15 b c) := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem compactFiveAll : ∀ a b c : Point, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c) :=
  scanPoint (fun a => ∀ b c, (Atom.five a b c).OK = true → fastTab (Atom.five a b c) = some (Atom.five a b c))
    compactFiveAt0 compactFiveAt1 compactFiveAt2 compactFiveAt3 compactFiveAt4 compactFiveAt5 compactFiveAt6 compactFiveAt7 compactFiveAt8 compactFiveAt9 compactFiveAt10 compactFiveAt11 compactFiveAt12 compactFiveAt13 compactFiveAt14 compactFiveAt15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem fiveCompactOriginal (a b c : Point) (h : (Atom.five a b c).OK = true) : tabRead (Atom.five a b c) = some (Atom.five a b c) := (tabRead_eq_fastTab _).trans (compactFiveAll a b c h)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem readIndex (x : Atom) (hx : x.OK = true) :
    entries[x.index]? = some x := by
  cases x with
  | unused => exact (tabRead_eq_fastTab _).trans rfl
  | orient a b c => exact orientCompactOriginal a b c hx
  | upper a b c => exact upperCompactOriginal a b c hx
  | lower a b c => exact lowerCompactOriginal a b c hx
  | endpoint a d => exact endpointCompactOriginal a d hx
  | five a b c => exact fiveCompactOriginal a b c hx

noncomputable def Atom.value (h : Table) (x : Atom) : Bool := by
  classical
  exact match x with
    | .unused => false
    | .orient a b c => h a b c
    | .upper a c d => decide (Quad h true a c d)
    | .lower a c d => decide (Quad h false a c d)
    | .endpoint a d => decide (∃ c : Point, Quad h true a c d)
    | .five a d e => decide (Five h false a d e)

noncomputable def valuation (h : Table) (i : Nat) : Bool :=
  (entries[i]?.getD .unused).value h

theorem lookup_value (h : Table) {x : Atom} (hx : x.OK = true) :
    valuation h x.index = x.value h := by
  simp [valuation, readIndex x hx]

private inductive Row where
  | packet (a b c d : Point) («omit» : Fin 4) (s : Bool)
  | start (a b c d : Point) (s : Bool)
  | flag (a c d : Point) (s : Bool)
  | turn (a c d : Point) (s : Bool)
  | extend (a c d e : Point) (s : Bool)
  | avoid (a d e b : Point)
  | stop (a d e f : Point)
  | central (i : Fin 4)

private abbrev Lit := Atom × Bool
private def chainAtom (s : Bool) (a c d : Point) : Atom :=
  if s then .upper a c d else .lower a c d

private def Row.lits : Row → List Lit
  | .packet a b c d «omit» s =>
    let x := Atom.orient a b c
    let y := Atom.orient a b d
    let z := Atom.orient a c d
    let w := Atom.orient b c d
    match «omit».val with
    | 0 => [(y,s),(z,!s),(w,s)]
    | 1 => [(x,s),(z,!s),(w,s)]
    | 2 => [(x,s),(y,!s),(w,s)]
    | _ => [(x,s),(y,!s),(z,s)]
  | .start a b c d s =>
    [(.orient a b c,!s),(.orient b c d,!s),(chainAtom s a c d,true)]
  | .flag a c d s => [(chainAtom s a c d,false),(.endpoint a d,s)]
  | .turn a c d s => [(chainAtom s a c d,false),(.orient a c d,s)]
  | .extend a c d e true => [(.upper a c d,false),(.orient c d e,false)]
  | .extend a c d e false => [(.lower a c d,false),(.orient c d e,true),(.five a d e,true)]
  | .avoid a d e b => [(.five a d e,false),(.orient a b e,false)]
  | .stop a d e f => [(.five a d e,false),(.orient d e f,true)]
  | .central i => match i.val with
    | 0 => [(.orient 6 7 8,true)]
    | 1 => [(.orient 6 7 9,true)]
    | 2 => [(.orient 6 8 9,false)]
    | _ => [(.orient 7 8 9,false)]

private def Row.ready : Row → Bool
  | .packet a b c d _ _ | .start a b c d _ => decide (a < b ∧ b < c ∧ c < d)
  | .extend _ _ d e _ => decide (d < e)
  | .avoid a _ e b => decide (a < b ∧ b < e)
  | .stop _ _ e f => decide (e < f)
  | _ => true

private def Satisfied (h : Table) : List Lit → Prop
  | [] => False
  | (x,b) :: xs => x.value h = b ∨ Satisfied h xs

private theorem row_satisfied (h : Table) (L : RowLaws h) (r : Row)
    (hr : r.ready = true) : Satisfied h r.lits := by
  classical
  cases r with
  | packet a b c d «omit» s =>
    obtain ⟨ab,bc,cd⟩ : a < b ∧ b < c ∧ c < d := of_decide_eq_true hr
    obtain ⟨w₀,w₁,w₂,w₃⟩ := L.packet ab bc cd
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) «omit» with rfl | rfl | rfl | rfl <;> cases s <;>
      simp [Row.lits, Satisfied, Atom.value] <;>
      first | exact w₀.1 | exact w₀.2 | exact w₁.1 | exact w₁.2 |
            exact w₂.1 | exact w₂.2 | exact w₃.1 | exact w₃.2
  | start a b c d s =>
    obtain ⟨ab,bc,cd⟩ : a < b ∧ b < c ∧ c < d := of_decide_eq_true hr
    have hu := L.uIntro ab bc cd
    have hv := L.vIntro ab bc cd
    cases s <;> cases e₁ : h a b c <;> cases e₂ : h b c d <;>
      simp_all [Row.lits, chainAtom, Satisfied, Atom.value]
  | flag a c d s =>
    have u := L.uFlag (a:=a) (c:=c) (d:=d)
    have v := L.vNoFlag (a:=a) (c:=c) (d:=d)
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> grind
  | turn a c d s =>
    have u := L.uTurn (a:=a) (c:=c) (d:=d)
    have v := L.vTurn (a:=a) (c:=c) (d:=d)
    cases s <;> simp [Row.lits, chainAtom, Satisfied, Atom.value] <;> grind
  | extend a c d e s =>
    have de : d < e := of_decide_eq_true hr
    have u := L.uStop (a:=a) (c:=c) (d:=d) (e:=e)
    have v := L.vGrow (a:=a) (c:=c) (d:=d) (e:=e)
    cases s <;> cases e₁ : h c d e <;> simp_all [Row.lits, Satisfied, Atom.value] <;> grind
  | avoid a d e b =>
    obtain ⟨ab,be⟩ : a < b ∧ b < e := of_decide_eq_true hr
    have z := L.zNoTurn (d:=d) (a:=a) (b:=b) (e:=e)
    simp [Row.lits, Satisfied, Atom.value]
    grind
  | stop a d e f =>
    have ef : e < f := of_decide_eq_true hr
    have z := L.zStop (a:=a) (d:=d) (e:=e) (f:=f)
    simp [Row.lits, Satisfied, Atom.value]
    grind
  | central i =>
    obtain ⟨p,q,r,s⟩ := L.central
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) i with rfl | rfl | rfl | rfl <;> simp [Row.lits, Satisfied, Atom.value, p, q, r, s]

private def points := List.finRange 16
private def afterP (a : Point) := points.filter (fun b => decide (a < b))
private def gap (a : Point) (k : Nat) := points.filter (fun b => decide (a.val+k ≤ b.val))

private def quadRows : List Row :=
  points.flatMap fun a => (afterP a).flatMap fun b => (afterP b).flatMap fun c =>
    (afterP c).flatMap fun d =>
      ((List.finRange 4).flatMap fun i => [Row.packet a b c d i false, .packet a b c d i true]) ++
        [.start a b c d true, .start a b c d false]

private def chainRows : List Row :=
  points.flatMap fun a => (gap a 2).flatMap fun c => (afterP c).flatMap fun d =>
    [Row.flag a c d true, .flag a c d false, .turn a c d true, .turn a c d false] ++
      ((afterP d).flatMap fun e => [.extend a c d e true, .extend a c d e false])

private def fiveRows : List Row :=
  points.flatMap fun a => (gap a 3).flatMap fun d => (afterP d).flatMap fun e =>
    ((points.filter (fun b => decide (a < b ∧ b < e))).map fun b => Row.avoid a d e b) ++
      ((afterP e).map fun f => Row.stop a d e f)

private def rows : List Row :=
  ((quadRows ++ chainRows) ++ fiveRows) ++ (List.finRange 4).map Row.central

private def Row.bounds : Row → Prop
  | .packet a b c d _ _ | .start a b c d _ => a < b ∧ b < c ∧ c < d
  | .flag a c d _ | .turn a c d _ => a.val + 2 ≤ c.val ∧ c < d
  | .extend a c d e _ => a.val + 2 ≤ c.val ∧ c < d ∧ d < e
  | .avoid a d e b => a.val + 3 ≤ d.val ∧ d < e ∧ a < b ∧ b < e
  | .stop a d e f => a.val + 3 ≤ d.val ∧ d < e ∧ e < f
  | .central _ => True

private theorem row_ok (r : Row) (hb : r.bounds) :
    (r.ready && r.lits.all (fun p => p.1.OK)) = true := by
  cases r with
  | packet a b c d i s =>
    change a < b ∧ b < c ∧ c < d at hb
    simp only [Row.ready, Row.lits]
    split <;> simp [Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | start a b c d s =>
    change a < b ∧ b < c ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | flag a c d s =>
    change a.val + 2 ≤ c.val ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | turn a c d s =>
    change a.val + 2 ≤ c.val ∧ c < d at hb
    cases s <;> simp [Row.ready, Row.lits, chainAtom, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | extend a c d e s =>
    change a.val + 2 ≤ c.val ∧ c < d ∧ d < e at hb
    cases s <;> simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | avoid a d e b =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ a < b ∧ b < e at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | stop a d e f =>
    change a.val + 3 ≤ d.val ∧ d < e ∧ e < f at hb
    simp [Row.ready, Row.lits, Atom.OK, List.all] <;> simp only [Fin.lt_def] at * <;> (repeat' constructor) <;> omega
  | central i =>
    exact (by decide +kernel : ∀ i : Fin 4, ((Row.central i).ready &&
      (Row.central i).lits.all (fun p => p.1.OK)) = true) i

private theorem from_after {a b : Point} (h : b ∈ afterP a) : a < b :=
  of_decide_eq_true (List.mem_filter.mp h).2

private theorem from_gap {a b : Point} {k : Nat} (h : b ∈ gap a k) : a.val+k ≤ b.val :=
  of_decide_eq_true (List.mem_filter.mp h).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
private theorem rows_checked :
    rows.all (fun r => r.ready && r.lits.all (fun p => p.1.OK)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply row_ok r
  simp only [rows, quadRows, chainRows, fiveRows, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ((quad | chain) | five) | central
  · rcases quad with ⟨a, _, b, hb, c, hc, d, hd, rows⟩
    have valid := And.intro (from_after hb) (And.intro (from_after hc) (from_after hd))
    rcases rows with packet | start
    · rcases packet with ⟨i, _, rfl | rfl⟩ <;> exact valid
    · rcases start with rfl | rfl <;> exact valid
  · rcases chain with ⟨a, _, c, hc, d, hd, rows⟩
    have valid := And.intro (from_gap hc) (from_after hd)
    rcases rows with fixed | extended
    · rcases fixed with rfl | rfl | rfl | rfl <;> exact valid
    · rcases extended with ⟨e, he, rfl | rfl⟩ <;>
        exact ⟨valid.1, valid.2, from_after he⟩
  · rcases five with ⟨a, _, d, hd, e, he, rows⟩
    rcases rows with avoided | stopped
    · rcases avoided with ⟨b, hb, rfl⟩
      have hab : a < b ∧ b < e := of_decide_eq_true (List.mem_filter.mp hb).2
      exact ⟨from_gap hd, from_after he, hab⟩
    · rcases stopped with ⟨f, hf, rfl⟩
      exact ⟨from_gap hd, from_after he, from_after hf⟩
  · rcases central with ⟨i, _, rfl⟩
    trivial

def raw : Array (Array Nat) :=
  (rows.map fun r => (r.lits.map fun p => 2*p.1.index + (if p.2 then 0 else 1)).toArray).toArray

private theorem raw_of_rows (h : Table) (L : RowLaws h) :
    ∀ c ∈ raw, ∃ l ∈ c, valuation h (l / 2) = decide (l % 2 = 0) := by
  intro c hc
  simp only [raw, List.mem_toArray, List.mem_map] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  have checked := List.all_eq_true.mp rows_checked r hr
  have ok : r.ready = true ∧ r.lits.all (fun p => p.1.OK) = true := by
    simpa using checked
  have witness (xs : List Lit) (sat : Satisfied h xs) :
      ∃ p ∈ xs, p.1.value h = p.2 := by
    induction xs with
    | nil => exact False.elim sat
    | cons p xs ih =>
      obtain ⟨x, b⟩ := p
      rcases sat with hp | hs
      · exact ⟨(x, b), List.mem_cons_self, hp⟩
      · obtain ⟨q, hq, hv⟩ := ih hs
        exact ⟨q, List.mem_cons_of_mem _ hq, hv⟩
  obtain ⟨⟨x, b⟩, hmem, hval⟩ := witness r.lits (row_satisfied h L r ok.1)
  have hx := List.all_eq_true.mp ok.2 (x, b) hmem
  have hv : valuation h x.index = b := (lookup_value h hx).trans hval
  refine ⟨2 * x.index + (if b then 0 else 1), List.mem_toArray.mpr
    (List.mem_map.mpr ⟨(x, b), hmem, rfl⟩), ?_⟩
  have div_eq : (2 * x.index + (if b then 0 else 1)) / 2 = x.index := by
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  rw [div_eq, hv]
  cases b <;> simp

private def clauseDisjunction (v : Nat → Bool) : List (Nat × Bool) → Prop
  | [] => False
  | (i, b) :: xs => v i = b ∨ clauseDisjunction v xs

private theorem typedClause (h : Table) (L : RowLaws h) (r : Row)
    (check : (r.ready && r.lits.all (fun p => p.1.OK)) = true) :
    clauseDisjunction (valuation h) (r.lits.map (fun p => (p.1.index, p.2))) := by
  have ok : r.ready = true ∧ r.lits.all (fun p => p.1.OK) = true := by simpa using check
  have sound (xs : List Lit) (test : xs.all (fun p => p.1.OK) = true) (s : Satisfied h xs) :
      clauseDisjunction (valuation h) (xs.map (fun p => (p.1.index, p.2))) := by
    induction xs with
    | nil => exact False.elim s
    | cons p xs ih =>
      obtain ⟨x,b⟩ := p
      have hx : x.OK = true ∧ xs.all (fun p => p.1.OK) = true := by simpa using test
      rcases s with hs | hs
      · exact Or.inl ((lookup_value h hx.1).trans hs)
      · exact Or.inr (ih hx.2 hs)
  exact sound _ ok.2 (row_satisfied h L r ok.1)

private theorem trueRejectsFalse {x : Bool} (k : x = true) : x = false → False := by simp [k]
private theorem falseRejectsTrue {x : Bool} (k : x = false) : x = true → False := by simp [k]

private theorem checkedRow19 (h : Table) (L : RowLaws h) : valuation h 1 = true ∨ valuation h 107 = true ∨ valuation h 564 = true ∨ False :=
  typedClause h L (.start 0 1 2 4 false) (by decide)

private theorem checkedRow29 (h : Table) (L : RowLaws h) : valuation h 1 = true ∨ valuation h 108 = true ∨ valuation h 566 = true ∨ False :=
  typedClause h L (.start 0 1 2 5 false) (by decide)

private theorem checkedRow39 (h : Table) (L : RowLaws h) : valuation h 1 = true ∨ valuation h 109 = true ∨ valuation h 568 = true ∨ False :=
  typedClause h L (.start 0 1 2 6 false) (by decide)

private theorem checkedRow928 (h : Table) (L : RowLaws h) : valuation h 15 = false ∨ valuation h 198 = false ∨ valuation h 589 = true ∨ False :=
  typedClause h L (.start 0 2 3 5 true) (by decide)

private theorem checkedRow939 (h : Table) (L : RowLaws h) : valuation h 15 = true ∨ valuation h 199 = true ∨ valuation h 592 = true ∨ False :=
  typedClause h L (.start 0 2 3 6 false) (by decide)

private theorem checkedRow4459 (h : Table) (L : RowLaws h) : valuation h 96 = true ∨ valuation h 551 = true ∨ valuation h 732 = true ∨ False :=
  typedClause h L (.start 0 11 12 13 false) (by decide)

private theorem checkedRow4578 (h : Table) (L : RowLaws h) : valuation h 106 = false ∨ valuation h 199 = false ∨ valuation h 747 = true ∨ False :=
  typedClause h L (.start 1 2 3 6 true) (by decide)

private theorem checkedRow4678 (h : Table) (L : RowLaws h) : valuation h 107 = false ∨ valuation h 209 = false ∨ valuation h 767 = true ∨ False :=
  typedClause h L (.start 1 2 4 5 true) (by decide)

private theorem checkedRow4688 (h : Table) (L : RowLaws h) : valuation h 107 = false ∨ valuation h 210 = false ∨ valuation h 769 = true ∨ False :=
  typedClause h L (.start 1 2 4 6 true) (by decide)

private theorem checkedRow4788 (h : Table) (L : RowLaws h) : valuation h 108 = false ∨ valuation h 220 = false ∨ valuation h 789 = true ∨ False :=
  typedClause h L (.start 1 2 5 6 true) (by decide)

private theorem checkedRow4894 (h : Table) (L : RowLaws h) : valuation h 109 = false ∨ valuation h 111 = true ∨ valuation h 231 = false ∨ False :=
  typedClause h L (.packet 1 2 6 8 2 false) (by decide)

private theorem checkedRow5058 (h : Table) (L : RowLaws h) : valuation h 111 = false ∨ valuation h 247 = false ∨ valuation h 843 = true ∨ False :=
  typedClause h L (.start 1 2 8 9 true) (by decide)

private theorem checkedRow8209 (h : Table) (L : RowLaws h) : valuation h 197 = true ∨ valuation h 276 = true ∨ valuation h 902 = true ∨ False :=
  typedClause h L (.start 2 3 4 6 false) (by decide)

private theorem checkedRow8309 (h : Table) (L : RowLaws h) : valuation h 198 = true ∨ valuation h 286 = true ∨ valuation h 922 = true ∨ False :=
  typedClause h L (.start 2 3 5 6 false) (by decide)

private theorem checkedRow8409 (h : Table) (L : RowLaws h) : valuation h 199 = true ∨ valuation h 296 = true ∨ valuation h 942 = true ∨ False :=
  typedClause h L (.start 2 3 6 7 false) (by decide)

private theorem checkedRow8859 (h : Table) (L : RowLaws h) : valuation h 209 = true ∨ valuation h 341 = true ∨ valuation h 922 = true ∨ False :=
  typedClause h L (.start 2 4 5 6 false) (by decide)

private theorem checkedRow8979 (h : Table) (L : RowLaws h) : valuation h 210 = true ∨ valuation h 353 = true ∨ valuation h 946 = true ∨ False :=
  typedClause h L (.start 2 4 6 9 false) (by decide)

private theorem checkedRow9068 (h : Table) (L : RowLaws h) : valuation h 211 = false ∨ valuation h 362 = false ∨ valuation h 963 = true ∨ False :=
  typedClause h L (.start 2 4 7 10 true) (by decide)

private theorem checkedRow9348 (h : Table) (L : RowLaws h) : valuation h 216 = false ∨ valuation h 390 = false ∨ valuation h 1019 = true ∨ False :=
  typedClause h L (.start 2 4 12 13 true) (by decide)

private theorem checkedRow9439 (h : Table) (L : RowLaws h) : valuation h 220 = true ∨ valuation h 399 = true ∨ valuation h 948 = true ∨ False :=
  typedClause h L (.start 2 5 6 10 false) (by decide)

private theorem checkedRow9469 (h : Table) (L : RowLaws h) : valuation h 220 = true ∨ valuation h 402 = true ∨ valuation h 954 = true ∨ False :=
  typedClause h L (.start 2 5 6 13 false) (by decide)

private theorem checkedRow9518 (h : Table) (L : RowLaws h) : valuation h 221 = false ∨ valuation h 407 = false ∨ valuation h 963 = true ∨ False :=
  typedClause h L (.start 2 5 7 10 true) (by decide)

private theorem checkedRow9898 (h : Table) (L : RowLaws h) : valuation h 230 = false ∨ valuation h 445 = false ∨ valuation h 967 = true ∨ False :=
  typedClause h L (.start 2 6 7 12 true) (by decide)

private theorem checkedRow9939 (h : Table) (L : RowLaws h) : valuation h 231 = true ∨ valuation h 449 = true ∨ valuation h 976 = true ∨ False :=
  typedClause h L (.start 2 6 8 9 false) (by decide)

private theorem checkedRow10499 (h : Table) (L : RowLaws h) : valuation h 247 = true ∨ valuation h 505 = true ∨ valuation h 990 = true ∨ False :=
  typedClause h L (.start 2 8 9 10 false) (by decide)

private theorem checkedRow10959 (h : Table) (L : RowLaws h) : valuation h 265 = true ∨ valuation h 551 = true ∨ valuation h 1020 = true ∨ False :=
  typedClause h L (.start 2 11 12 13 false) (by decide)

private theorem checkedRow11178 (h : Table) (L : RowLaws h) : valuation h 276 = false ∨ valuation h 353 = false ∨ valuation h 1055 = true ∨ False :=
  typedClause h L (.start 3 4 6 9 true) (by decide)

private theorem checkedRow11638 (h : Table) (L : RowLaws h) : valuation h 286 = false ∨ valuation h 399 = false ∨ valuation h 1057 = true ∨ False :=
  typedClause h L (.start 3 5 6 10 true) (by decide)

private theorem checkedRow11668 (h : Table) (L : RowLaws h) : valuation h 286 = false ∨ valuation h 402 = false ∨ valuation h 1063 = true ∨ False :=
  typedClause h L (.start 3 5 6 13 true) (by decide)

private theorem checkedRow11779 (h : Table) (L : RowLaws h) : valuation h 288 = true ∨ valuation h 413 = true ∨ valuation h 1086 = true ∨ False :=
  typedClause h L (.start 3 5 8 9 false) (by decide)

private theorem checkedRow12098 (h : Table) (L : RowLaws h) : valuation h 296 = false ∨ valuation h 445 = false ∨ valuation h 1077 = true ∨ False :=
  typedClause h L (.start 3 6 7 12 true) (by decide)

private theorem checkedRow12139 (h : Table) (L : RowLaws h) : valuation h 297 = true ∨ valuation h 449 = true ∨ valuation h 1086 = true ∨ False :=
  typedClause h L (.start 3 6 8 9 false) (by decide)

private theorem checkedRow12699 (h : Table) (L : RowLaws h) : valuation h 313 = true ∨ valuation h 505 = true ∨ valuation h 1100 = true ∨ False :=
  typedClause h L (.start 3 8 9 10 false) (by decide)

private theorem checkedRow12728 (h : Table) (L : RowLaws h) : valuation h 313 = false ∨ valuation h 508 = false ∨ valuation h 1105 = true ∨ False :=
  typedClause h L (.start 3 8 9 13 true) (by decide)

private theorem checkedRow13253 (h : Table) (L : RowLaws h) : valuation h 341 = true ∨ valuation h 351 = false ∨ valuation h 396 = true ∨ False :=
  typedClause h L (.packet 4 5 6 7 1 true) (by decide)

private theorem checkedRow13255 (h : Table) (L : RowLaws h) : valuation h 341 = true ∨ valuation h 342 = false ∨ valuation h 396 = true ∨ False :=
  typedClause h L (.packet 4 5 6 7 2 true) (by decide)

private theorem checkedRow13259 (h : Table) (L : RowLaws h) : valuation h 341 = true ∨ valuation h 396 = true ∨ valuation h 1142 = true ∨ False :=
  typedClause h L (.start 4 5 6 7 false) (by decide)

private theorem checkedRow13279 (h : Table) (L : RowLaws h) : valuation h 341 = true ∨ valuation h 398 = true ∨ valuation h 1146 = true ∨ False :=
  typedClause h L (.start 4 5 6 9 false) (by decide)

private theorem checkedRow13369 (h : Table) (L : RowLaws h) : valuation h 342 = true ∨ valuation h 407 = true ∨ valuation h 1164 = true ∨ False :=
  typedClause h L (.start 4 5 7 10 false) (by decide)

private theorem checkedRow13429 (h : Table) (L : RowLaws h) : valuation h 343 = true ∨ valuation h 413 = true ∨ valuation h 1176 = true ∨ False :=
  typedClause h L (.start 4 5 8 9 false) (by decide)

private theorem checkedRow13733 (h : Table) (L : RowLaws h) : valuation h 351 = true ∨ valuation h 363 = false ∨ valuation h 444 = true ∨ False :=
  typedClause h L (.packet 4 6 7 11 1 true) (by decide)

private theorem checkedRow13789 (h : Table) (L : RowLaws h) : valuation h 352 = true ∨ valuation h 449 = true ∨ valuation h 1176 = true ∨ False :=
  typedClause h L (.start 4 6 8 9 false) (by decide)

private theorem checkedRow14209 (h : Table) (L : RowLaws h) : valuation h 362 = true ∨ valuation h 491 = true ∨ valuation h 1204 = true ∨ False :=
  typedClause h L (.start 4 7 10 12 false) (by decide)

private theorem checkedRow14809 (h : Table) (L : RowLaws h) : valuation h 386 = true ∨ valuation h 551 = true ∨ valuation h 1220 = true ∨ False :=
  typedClause h L (.start 4 11 12 13 false) (by decide)

private theorem checkedRow14869 (h : Table) (L : RowLaws h) : valuation h 390 = true ∨ valuation h 557 = true ∨ valuation h 1226 = true ∨ False :=
  typedClause h L (.start 4 12 13 14 false) (by decide)

private theorem checkedRow14933 (h : Table) (L : RowLaws h) : valuation h 396 = true ∨ valuation h 408 = false ∨ valuation h 444 = true ∨ False :=
  typedClause h L (.packet 5 6 7 11 1 true) (by decide)

private theorem checkedRow15578 (h : Table) (L : RowLaws h) : valuation h 413 = false ∨ valuation h 508 = false ∨ valuation h 1267 = true ∨ False :=
  typedClause h L (.start 5 8 9 13 true) (by decide)

private theorem checkedRow16200 (h : Table) (L : RowLaws h) : valuation h 446 = false ∨ valuation h 459 = true ∨ valuation h 487 = false ∨ False :=
  typedClause h L (.packet 6 7 9 13 0 false) (by decide)

private theorem checkedRow16248 (h : Table) (L : RowLaws h) : valuation h 443 = false ∨ valuation h 491 = false ∨ valuation h 1331 = true ∨ False :=
  typedClause h L (.start 6 7 10 12 true) (by decide)

private theorem checkedRow16289 (h : Table) (L : RowLaws h) : valuation h 444 = true ∨ valuation h 495 = true ∨ valuation h 1340 = true ∨ False :=
  typedClause h L (.start 6 7 11 12 false) (by decide)

private theorem checkedRow16324 (h : Table) (L : RowLaws h) : valuation h 445 = false ∨ valuation h 446 = true ∨ valuation h 499 = false ∨ False :=
  typedClause h L (.packet 6 7 12 13 2 false) (by decide)

private theorem checkedRow16328 (h : Table) (L : RowLaws h) : valuation h 445 = false ∨ valuation h 499 = false ∨ valuation h 1347 = true ∨ False :=
  typedClause h L (.start 6 7 12 13 true) (by decide)

private theorem checkedRow16383 (h : Table) (L : RowLaws h) : valuation h 449 = true ∨ valuation h 456 = false ∨ valuation h 505 = true ∨ False :=
  typedClause h L (.packet 6 8 9 10 1 true) (by decide)

private theorem checkedRow16389 (h : Table) (L : RowLaws h) : valuation h 449 = true ∨ valuation h 505 = true ∨ valuation h 1318 = true ∨ False :=
  typedClause h L (.start 6 8 9 10 false) (by decide)

private theorem checkedRow16419 (h : Table) (L : RowLaws h) : valuation h 449 = true ∨ valuation h 508 = true ∨ valuation h 1324 = true ∨ False :=
  typedClause h L (.start 6 8 9 13 false) (by decide)

private theorem checkedRow16808 (h : Table) (L : RowLaws h) : valuation h 463 = false ∨ valuation h 547 = false ∨ valuation h 1351 = true ∨ False :=
  typedClause h L (.start 6 10 12 15 true) (by decide)

private theorem checkedRow16939 (h : Table) (L : RowLaws h) : valuation h 474 = true ∨ valuation h 560 = true ∨ valuation h 1358 = true ∨ False :=
  typedClause h L (.start 6 13 14 15 false) (by decide)

private theorem checkedRow16943 (h : Table) (L : RowLaws h) : valuation h 477 = true ∨ valuation h 484 = false ∨ valuation h 505 = true ∨ False :=
  typedClause h L (.packet 7 8 9 10 1 true) (by decide)

private theorem checkedRow16949 (h : Table) (L : RowLaws h) : valuation h 477 = true ∨ valuation h 505 = true ∨ valuation h 1360 = true ∨ False :=
  typedClause h L (.start 7 8 9 10 false) (by decide)

private theorem checkedRow17153 (h : Table) (L : RowLaws h) : valuation h 484 = true ∨ valuation h 490 = false ∨ valuation h 526 = true ∨ False :=
  typedClause h L (.packet 7 9 10 11 1 true) (by decide)

private theorem checkedRow17279 (h : Table) (L : RowLaws h) : valuation h 487 = true ∨ valuation h 538 = true ∨ valuation h 1396 = true ∨ False :=
  typedClause h L (.start 7 9 13 14 false) (by decide)

private theorem checkedRow17469 (h : Table) (L : RowLaws h) : valuation h 499 = true ∨ valuation h 557 = true ∨ valuation h 1396 = true ∨ False :=
  typedClause h L (.start 7 12 13 14 false) (by decide)

private theorem checkedRow17918 (h : Table) (L : RowLaws h) : valuation h 527 = false ∨ valuation h 547 = false ∨ valuation h 1443 = true ∨ False :=
  typedClause h L (.start 9 10 12 15 true) (by decide)

private theorem checkedRow18049 (h : Table) (L : RowLaws h) : valuation h 538 = true ∨ valuation h 560 = true ∨ valuation h 1450 = true ∨ False :=
  typedClause h L (.start 9 13 14 15 false) (by decide)

private theorem checkedRow18119 (h : Table) (L : RowLaws h) : valuation h 545 = true ∨ valuation h 557 = true ∨ valuation h 1458 = true ∨ False :=
  typedClause h L (.start 10 12 13 14 false) (by decide)

private theorem checkedRow18237 (h : Table) (L : RowLaws h) : valuation h 564 = false ∨ valuation h 211 = true ∨ valuation h 1487 = true ∨ False :=
  typedClause h L (.extend 0 2 4 7 false) (by decide)

private theorem checkedRow18245 (h : Table) (L : RowLaws h) : valuation h 564 = false ∨ valuation h 215 = true ∨ valuation h 1491 = true ∨ False :=
  typedClause h L (.extend 0 2 4 11 false) (by decide)

private theorem checkedRow18247 (h : Table) (L : RowLaws h) : valuation h 564 = false ∨ valuation h 216 = true ∨ valuation h 1492 = true ∨ False :=
  typedClause h L (.extend 0 2 4 12 false) (by decide)

private theorem checkedRow18261 (h : Table) (L : RowLaws h) : valuation h 566 = false ∨ valuation h 221 = true ∨ valuation h 1498 = true ∨ False :=
  typedClause h L (.extend 0 2 5 7 false) (by decide)

private theorem checkedRow18283 (h : Table) (L : RowLaws h) : valuation h 568 = false ∨ valuation h 230 = true ∨ valuation h 1508 = true ∨ False :=
  typedClause h L (.extend 0 2 6 7 false) (by decide)

private theorem checkedRow18442 (h : Table) (L : RowLaws h) : valuation h 589 = false ∨ valuation h 288 = false ∨ False :=
  typedClause h L (.extend 0 3 5 8 true) (by decide)

private theorem checkedRow18463 (h : Table) (L : RowLaws h) : valuation h 592 = false ∨ valuation h 296 = true ∨ valuation h 1508 = true ∨ False :=
  typedClause h L (.extend 0 3 6 7 false) (by decide)

private theorem checkedRow19265 (h : Table) (L : RowLaws h) : valuation h 732 = false ∨ valuation h 557 = true ∨ valuation h 1557 = true ∨ False :=
  typedClause h L (.extend 0 12 13 14 false) (by decide)

private theorem checkedRow19348 (h : Table) (L : RowLaws h) : valuation h 747 = false ∨ valuation h 297 = false ∨ False :=
  typedClause h L (.extend 1 3 6 8 true) (by decide)

private theorem checkedRow19480 (h : Table) (L : RowLaws h) : valuation h 767 = false ∨ valuation h 343 = false ∨ False :=
  typedClause h L (.extend 1 4 5 8 true) (by decide)

private theorem checkedRow19502 (h : Table) (L : RowLaws h) : valuation h 769 = false ∨ valuation h 352 = false ∨ False :=
  typedClause h L (.extend 1 4 6 8 true) (by decide)

private theorem checkedRow19634 (h : Table) (L : RowLaws h) : valuation h 789 = false ∨ valuation h 398 = false ∨ False :=
  typedClause h L (.extend 1 5 6 9 true) (by decide)

private theorem checkedRow19962 (h : Table) (L : RowLaws h) : valuation h 843 = false ∨ valuation h 508 = false ∨ False :=
  typedClause h L (.extend 1 8 9 13 true) (by decide)

private theorem checkedRow20205 (h : Table) (L : RowLaws h) : valuation h 902 = false ∨ valuation h 351 = true ∨ valuation h 1652 = true ∨ False :=
  typedClause h L (.extend 2 4 6 7 false) (by decide)

private theorem checkedRow20335 (h : Table) (L : RowLaws h) : valuation h 922 = false ∨ valuation h 396 = true ∨ valuation h 1652 = true ∨ False :=
  typedClause h L (.extend 2 5 6 7 false) (by decide)

private theorem checkedRow20471 (h : Table) (L : RowLaws h) : valuation h 942 = false ∨ valuation h 444 = true ∨ valuation h 1665 = true ∨ False :=
  typedClause h L (.extend 2 6 7 11 false) (by decide)

private theorem checkedRow20503 (h : Table) (L : RowLaws h) : valuation h 946 = false ∨ valuation h 456 = true ∨ valuation h 1679 = true ∨ False :=
  typedClause h L (.extend 2 6 9 10 false) (by decide)

private theorem checkedRow20521 (h : Table) (L : RowLaws h) : valuation h 948 = false ∨ valuation h 463 = true ∨ valuation h 1687 = true ∨ False :=
  typedClause h L (.extend 2 6 10 12 false) (by decide)

private theorem checkedRow20551 (h : Table) (L : RowLaws h) : valuation h 954 = false ∨ valuation h 1700 = false ∨ False :=
  typedClause h L (.flag 2 6 13 false) (by decide)

private theorem checkedRow20602 (h : Table) (L : RowLaws h) : valuation h 963 = false ∨ valuation h 1685 = true ∨ False :=
  typedClause h L (.flag 2 7 10 true) (by decide)

private theorem checkedRow20632 (h : Table) (L : RowLaws h) : valuation h 967 = false ∨ valuation h 499 = false ∨ False :=
  typedClause h L (.extend 2 7 12 13 true) (by decide)

private theorem checkedRow20661 (h : Table) (L : RowLaws h) : valuation h 976 = false ∨ valuation h 505 = true ∨ valuation h 1679 = true ∨ False :=
  typedClause h L (.extend 2 8 9 10 false) (by decide)

private theorem checkedRow20727 (h : Table) (L : RowLaws h) : valuation h 990 = false ∨ valuation h 1685 = false ∨ False :=
  typedClause h L (.flag 2 9 10 false) (by decide)

private theorem checkedRow20848 (h : Table) (L : RowLaws h) : valuation h 1019 = false ∨ valuation h 1700 = true ∨ False :=
  typedClause h L (.flag 2 12 13 true) (by decide)

private theorem checkedRow20853 (h : Table) (L : RowLaws h) : valuation h 1020 = false ∨ valuation h 557 = true ∨ valuation h 1701 = true ∨ False :=
  typedClause h L (.extend 2 12 13 14 false) (by decide)

private theorem checkedRow21058 (h : Table) (L : RowLaws h) : valuation h 1055 = false ∨ valuation h 459 = false ∨ False :=
  typedClause h L (.extend 3 6 9 13 true) (by decide)

private theorem checkedRow21064 (h : Table) (L : RowLaws h) : valuation h 1057 = false ∨ valuation h 1740 = true ∨ False :=
  typedClause h L (.flag 3 6 10 true) (by decide)

private theorem checkedRow21104 (h : Table) (L : RowLaws h) : valuation h 1063 = false ∨ valuation h 474 = false ∨ False :=
  typedClause h L (.extend 3 6 13 14 true) (by decide)

private theorem checkedRow21182 (h : Table) (L : RowLaws h) : valuation h 1077 = false ∨ valuation h 499 = false ∨ False :=
  typedClause h L (.extend 3 7 12 13 true) (by decide)

private theorem checkedRow21211 (h : Table) (L : RowLaws h) : valuation h 1086 = false ∨ valuation h 505 = true ∨ valuation h 1734 = true ∨ False :=
  typedClause h L (.extend 3 8 9 10 false) (by decide)

private theorem checkedRow21277 (h : Table) (L : RowLaws h) : valuation h 1100 = false ∨ valuation h 1740 = false ∨ False :=
  typedClause h L (.flag 3 9 10 false) (by decide)

private theorem checkedRow21316 (h : Table) (L : RowLaws h) : valuation h 1105 = false ∨ valuation h 538 = false ∨ False :=
  typedClause h L (.extend 3 9 13 14 true) (by decide)

private theorem checkedRow21439 (h : Table) (L : RowLaws h) : valuation h 1142 = false ∨ valuation h 443 = true ∨ valuation h 1764 = true ∨ False :=
  typedClause h L (.extend 4 6 7 10 false) (by decide)

private theorem checkedRow21441 (h : Table) (L : RowLaws h) : valuation h 1142 = false ∨ valuation h 444 = true ∨ valuation h 1765 = true ∨ False :=
  typedClause h L (.extend 4 6 7 11 false) (by decide)

private theorem checkedRow21443 (h : Table) (L : RowLaws h) : valuation h 1142 = false ∨ valuation h 445 = true ∨ valuation h 1766 = true ∨ False :=
  typedClause h L (.extend 4 6 7 12 false) (by decide)

private theorem checkedRow21473 (h : Table) (L : RowLaws h) : valuation h 1146 = false ∨ valuation h 456 = true ∨ valuation h 1779 = true ∨ False :=
  typedClause h L (.extend 4 6 9 10 false) (by decide)

private theorem checkedRow21579 (h : Table) (L : RowLaws h) : valuation h 1164 = false ∨ valuation h 491 = true ∨ valuation h 1787 = true ∨ False :=
  typedClause h L (.extend 4 7 10 12 false) (by decide)

private theorem checkedRow21631 (h : Table) (L : RowLaws h) : valuation h 1176 = false ∨ valuation h 505 = true ∨ valuation h 1779 = true ∨ False :=
  typedClause h L (.extend 4 8 9 10 false) (by decide)

private theorem checkedRow21771 (h : Table) (L : RowLaws h) : valuation h 1204 = false ∨ valuation h 547 = true ∨ valuation h 1799 = true ∨ False :=
  typedClause h L (.extend 4 10 12 15 false) (by decide)

private theorem checkedRow21823 (h : Table) (L : RowLaws h) : valuation h 1220 = false ∨ valuation h 557 = true ∨ valuation h 1801 = true ∨ False :=
  typedClause h L (.extend 4 12 13 14 false) (by decide)

private theorem checkedRow21841 (h : Table) (L : RowLaws h) : valuation h 1226 = false ∨ valuation h 560 = true ∨ valuation h 1804 = true ∨ False :=
  typedClause h L (.extend 4 13 14 15 false) (by decide)

private theorem checkedRow22048 (h : Table) (L : RowLaws h) : valuation h 1267 = false ∨ valuation h 538 = false ∨ False :=
  typedClause h L (.extend 5 9 13 14 true) (by decide)

private theorem checkedRow22237 (h : Table) (L : RowLaws h) : valuation h 1318 = false ∨ valuation h 526 = true ∨ valuation h 1850 = true ∨ False :=
  typedClause h L (.extend 6 9 10 11 false) (by decide)

private theorem checkedRow22269 (h : Table) (L : RowLaws h) : valuation h 1324 = false ∨ valuation h 1864 = false ∨ False :=
  typedClause h L (.flag 6 9 13 false) (by decide)

private theorem checkedRow22302 (h : Table) (L : RowLaws h) : valuation h 1331 = false ∨ valuation h 545 = false ∨ False :=
  typedClause h L (.extend 6 10 12 13 true) (by decide)

private theorem checkedRow22331 (h : Table) (L : RowLaws h) : valuation h 1340 = false ∨ valuation h 551 = true ∨ valuation h 1861 = true ∨ False :=
  typedClause h L (.extend 6 11 12 13 false) (by decide)

private theorem checkedRow22354 (h : Table) (L : RowLaws h) : valuation h 1347 = false ∨ valuation h 1864 = true ∨ False :=
  typedClause h L (.flag 6 12 13 true) (by decide)

private theorem checkedRow22368 (h : Table) (L : RowLaws h) : valuation h 1351 = false ∨ valuation h 1869 = true ∨ False :=
  typedClause h L (.flag 6 12 15 true) (by decide)

private theorem checkedRow22383 (h : Table) (L : RowLaws h) : valuation h 1358 = false ∨ valuation h 1869 = false ∨ False :=
  typedClause h L (.flag 6 14 15 false) (by decide)

private theorem checkedRow22393 (h : Table) (L : RowLaws h) : valuation h 1360 = false ∨ valuation h 527 = true ∨ valuation h 1872 = true ∨ False :=
  typedClause h L (.extend 7 9 10 12 false) (by decide)

private theorem checkedRow22531 (h : Table) (L : RowLaws h) : valuation h 1396 = false ∨ valuation h 560 = true ∨ valuation h 1889 = true ∨ False :=
  typedClause h L (.extend 7 13 14 15 false) (by decide)

private theorem checkedRow22682 (h : Table) (L : RowLaws h) : valuation h 1443 = false ∨ valuation h 1915 = true ∨ False :=
  typedClause h L (.flag 9 12 15 true) (by decide)

private theorem checkedRow22697 (h : Table) (L : RowLaws h) : valuation h 1450 = false ∨ valuation h 1915 = false ∨ False :=
  typedClause h L (.flag 9 14 15 false) (by decide)

private theorem checkedRow22723 (h : Table) (L : RowLaws h) : valuation h 1458 = false ∨ valuation h 560 = true ∨ valuation h 1920 = true ∨ False :=
  typedClause h L (.extend 10 13 14 15 false) (by decide)

private theorem checkedRow22955 (h : Table) (L : RowLaws h) : valuation h 1487 = false ∨ valuation h 363 = true ∨ False :=
  typedClause h L (.stop 0 4 7 11) (by decide)

private theorem checkedRow23015 (h : Table) (L : RowLaws h) : valuation h 1491 = false ∨ valuation h 389 = true ∨ False :=
  typedClause h L (.stop 0 4 11 15) (by decide)

private theorem checkedRow23026 (h : Table) (L : RowLaws h) : valuation h 1492 = false ∨ valuation h 96 = false ∨ False :=
  typedClause h L (.avoid 0 4 12 11) (by decide)

private theorem checkedRow23095 (h : Table) (L : RowLaws h) : valuation h 1498 = false ∨ valuation h 408 = true ∨ False :=
  typedClause h L (.stop 0 5 7 11) (by decide)

private theorem checkedRow23221 (h : Table) (L : RowLaws h) : valuation h 1508 = false ∨ valuation h 444 = true ∨ False :=
  typedClause h L (.stop 0 6 7 11) (by decide)

private theorem checkedRow23813 (h : Table) (L : RowLaws h) : valuation h 1557 = false ∨ valuation h 560 = true ∨ False :=
  typedClause h L (.stop 0 13 14 15) (by decide)

private theorem checkedRow24827 (h : Table) (L : RowLaws h) : valuation h 1652 = false ∨ valuation h 444 = true ∨ False :=
  typedClause h L (.stop 2 6 7 11) (by decide)

private theorem checkedRow24965 (h : Table) (L : RowLaws h) : valuation h 1665 = false ∨ valuation h 215 = false ∨ False :=
  typedClause h L (.avoid 2 7 11 4) (by decide)

private theorem checkedRow25115 (h : Table) (L : RowLaws h) : valuation h 1679 = false ∨ valuation h 526 = true ∨ False :=
  typedClause h L (.stop 2 9 10 11) (by decide)

private theorem checkedRow25200 (h : Table) (L : RowLaws h) : valuation h 1687 = false ∨ valuation h 265 = false ∨ False :=
  typedClause h L (.avoid 2 10 12 11) (by decide)

private theorem checkedRow25335 (h : Table) (L : RowLaws h) : valuation h 1701 = false ∨ valuation h 560 = true ∨ False :=
  typedClause h L (.stop 2 13 14 15) (by decide)

private theorem checkedRow25630 (h : Table) (L : RowLaws h) : valuation h 1734 = false ∨ valuation h 526 = true ∨ False :=
  typedClause h L (.stop 3 9 10 11) (by decide)

private theorem checkedRow25880 (h : Table) (L : RowLaws h) : valuation h 1764 = false ∨ valuation h 490 = true ∨ False :=
  typedClause h L (.stop 4 7 10 11) (by decide)

private theorem checkedRow25894 (h : Table) (L : RowLaws h) : valuation h 1765 = false ∨ valuation h 498 = true ∨ False :=
  typedClause h L (.stop 4 7 11 15) (by decide)

private theorem checkedRow25901 (h : Table) (L : RowLaws h) : valuation h 1766 = false ∨ valuation h 386 = false ∨ False :=
  typedClause h L (.avoid 4 7 12 11) (by decide)

private theorem checkedRow26010 (h : Table) (L : RowLaws h) : valuation h 1779 = false ∨ valuation h 526 = true ∨ False :=
  typedClause h L (.stop 4 9 10 11) (by decide)

private theorem checkedRow26081 (h : Table) (L : RowLaws h) : valuation h 1787 = false ∨ valuation h 386 = false ∨ False :=
  typedClause h L (.avoid 4 10 12 11) (by decide)

private theorem checkedRow26181 (h : Table) (L : RowLaws h) : valuation h 1799 = false ∨ valuation h 389 = false ∨ False :=
  typedClause h L (.avoid 4 12 15 11) (by decide)

private theorem checkedRow26194 (h : Table) (L : RowLaws h) : valuation h 1801 = false ∨ valuation h 560 = true ∨ False :=
  typedClause h L (.stop 4 13 14 15) (by decide)

private theorem checkedRow26211 (h : Table) (L : RowLaws h) : valuation h 1804 = false ∨ valuation h 389 = false ∨ False :=
  typedClause h L (.avoid 4 14 15 11) (by decide)

private theorem checkedRow26515 (h : Table) (L : RowLaws h) : valuation h 1850 = false ∨ valuation h 444 = false ∨ False :=
  typedClause h L (.avoid 6 10 11 7) (by decide)

private theorem checkedRow26522 (h : Table) (L : RowLaws h) : valuation h 1850 = false ∨ valuation h 544 = true ∨ False :=
  typedClause h L (.stop 6 10 11 15) (by decide)

private theorem checkedRow26593 (h : Table) (L : RowLaws h) : valuation h 1861 = false ∨ valuation h 557 = true ∨ False :=
  typedClause h L (.stop 6 12 13 14) (by decide)

private theorem checkedRow26645 (h : Table) (L : RowLaws h) : valuation h 1872 = false ∨ valuation h 495 = false ∨ False :=
  typedClause h L (.avoid 7 10 12 11) (by decide)

private theorem checkedRow26736 (h : Table) (L : RowLaws h) : valuation h 1889 = false ∨ valuation h 498 = false ∨ False :=
  typedClause h L (.avoid 7 14 15 11) (by decide)

private theorem checkedRow26838 (h : Table) (L : RowLaws h) : valuation h 1920 = false ∨ valuation h 544 = false ∨ False :=
  typedClause h L (.avoid 10 14 15 11) (by decide)

private theorem checkedRow26847 (h : Table) (L : RowLaws h) : valuation h 449 = false ∨ False :=
  typedClause h L (.central 2) (by decide)

theorem signWord1098_impossible (h : Table) (L : RowLaws h)
    (s0 : h 0 1 2 = false)
    (s1 : h 1 2 3 = true)
    (s2 : h 2 3 4 = false)
    (s3 : h 3 4 5 = true)
    (s4 : h 4 5 6 = false)
    (s5 : h 5 6 7 = false)
    (s6 : h 6 7 8 = true)
    (s7 : h 7 8 9 = false)
    (s8 : h 8 9 10 = false)
    (s9 : h 9 10 11 = false)
    (s10 : h 10 11 12 = true)
    (s11 : h 11 12 13 = false)
    (s12 : h 12 13 14 = false)
    (s13 : h 13 14 15 = false)
    : False := by
  have sign0 : valuation h 1 = false :=
    (lookup_value h (x := .orient 0 1 2) (by decide)).trans s0
  have sign1 : valuation h 106 = true :=
    (lookup_value h (x := .orient 1 2 3) (by decide)).trans s1
  have sign2 : valuation h 197 = false :=
    (lookup_value h (x := .orient 2 3 4) (by decide)).trans s2
  have sign3 : valuation h 275 = true :=
    (lookup_value h (x := .orient 3 4 5) (by decide)).trans s3
  have sign4 : valuation h 341 = false :=
    (lookup_value h (x := .orient 4 5 6) (by decide)).trans s4
  have sign5 : valuation h 396 = false :=
    (lookup_value h (x := .orient 5 6 7) (by decide)).trans s5
  have sign6 : valuation h 441 = true :=
    (lookup_value h (x := .orient 6 7 8) (by decide)).trans s6
  have sign7 : valuation h 477 = false :=
    (lookup_value h (x := .orient 7 8 9) (by decide)).trans s7
  have sign8 : valuation h 505 = false :=
    (lookup_value h (x := .orient 8 9 10) (by decide)).trans s8
  have sign9 : valuation h 526 = false :=
    (lookup_value h (x := .orient 9 10 11) (by decide)).trans s9
  have sign10 : valuation h 541 = true :=
    (lookup_value h (x := .orient 10 11 12) (by decide)).trans s10
  have sign11 : valuation h 551 = false :=
    (lookup_value h (x := .orient 11 12 13) (by decide)).trans s11
  have sign12 : valuation h 557 = false :=
    (lookup_value h (x := .orient 12 13 14) (by decide)).trans s12
  have sign13 : valuation h 560 = false :=
    (lookup_value h (x := .orient 13 14 15) (by decide)).trans s13
  cases bv : valuation h 107 with
  | false =>
    have d0 : valuation h 449 = false :=
      (fun d => Or.elim d (fun z => z) (fun e => e.elim)) (checkedRow26847 h L)
    have d1 : valuation h 456 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun e => e.elim)))) (checkedRow16383 h L)
    have d2 : valuation h 1318 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16389 h L)
    have d3 : valuation h 484 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign7 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun e => e.elim)))) (checkedRow16943 h L)
    have d4 : valuation h 1360 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign7 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16949 h L)
    have d5 : valuation h 351 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun e => e.elim)))) (checkedRow13253 h L)
    have d6 : valuation h 342 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun e => e.elim)))) (checkedRow13255 h L)
    have d7 : valuation h 1142 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow13259 h L)
    have d8 : valuation h 490 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d3 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim)))) (checkedRow17153 h L)
    have d9 : valuation h 1850 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d2 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow22237 h L)
    have d10 : valuation h 1679 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim))) (checkedRow25115 h L)
    have d11 : valuation h 1734 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim))) (checkedRow25630 h L)
    have d12 : valuation h 1779 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim))) (checkedRow26010 h L)
    have d13 : valuation h 1861 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun e => e.elim))) (checkedRow26593 h L)
    have d14 : valuation h 1557 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun e => e.elim))) (checkedRow23813 h L)
    have d15 : valuation h 1701 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun e => e.elim))) (checkedRow25335 h L)
    have d16 : valuation h 1801 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun e => e.elim))) (checkedRow26194 h L)
    have d17 : valuation h 1146 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d1 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d12 z).elim) (fun e => e.elim)))) (checkedRow21473 h L)
    have d18 : valuation h 1764 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d8 z).elim) (fun e => e.elim))) (checkedRow25880 h L)
    have d19 : valuation h 444 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d9 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow26515 h L)
    have d20 : valuation h 544 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d9 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow26522 h L)
    have d21 : valuation h 976 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d10 z).elim) (fun e => e.elim)))) (checkedRow20661 h L)
    have d22 : valuation h 1086 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d11 z).elim) (fun e => e.elim)))) (checkedRow21211 h L)
    have d23 : valuation h 1340 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign11 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d13 z).elim) (fun e => e.elim)))) (checkedRow22331 h L)
    have d24 : valuation h 732 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d14 z).elim) (fun e => e.elim)))) (checkedRow19265 h L)
    have d25 : valuation h 1020 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d15 z).elim) (fun e => e.elim)))) (checkedRow20853 h L)
    have d26 : valuation h 1220 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d16 z).elim) (fun e => e.elim)))) (checkedRow21823 h L)
    have d27 : valuation h 398 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d17 z).elim) (fun e => e.elim)))) (checkedRow13279 h L)
    have d28 : valuation h 443 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d7 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d18 z).elim) (fun e => e.elim)))) (checkedRow21439 h L)
    have d29 : valuation h 363 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d5 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun e => e.elim)))) (checkedRow13733 h L)
    have d30 : valuation h 408 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun e => e.elim)))) (checkedRow14933 h L)
    have d31 : valuation h 495 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d23 z).elim) (fun e => e.elim)))) (checkedRow16289 h L)
    have d32 : valuation h 1765 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d7 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow21441 h L)
    have d33 : valuation h 1508 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun e => e.elim))) (checkedRow23221 h L)
    have d34 : valuation h 1652 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun e => e.elim))) (checkedRow24827 h L)
    have d35 : valuation h 1920 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d20 z).elim) (fun e => e.elim))) (checkedRow26838 h L)
    have d36 : valuation h 231 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d21 z).elim) (fun e => e.elim)))) (checkedRow9939 h L)
    have d37 : valuation h 297 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d22 z).elim) (fun e => e.elim)))) (checkedRow12139 h L)
    have d38 : valuation h 96 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign11 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d24 z).elim) (fun e => e.elim)))) (checkedRow4459 h L)
    have d39 : valuation h 265 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign11 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d25 z).elim) (fun e => e.elim)))) (checkedRow10959 h L)
    have d40 : valuation h 386 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign11 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d26 z).elim) (fun e => e.elim)))) (checkedRow14809 h L)
    have d41 : valuation h 789 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d27 z).elim) (fun e => e.elim))) (checkedRow19634 h L)
    have d42 : valuation h 1487 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d29 z).elim) (fun e => e.elim))) (checkedRow22955 h L)
    have d43 : valuation h 1498 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d30 z).elim) (fun e => e.elim))) (checkedRow23095 h L)
    have d44 : valuation h 1872 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d31 z).elim) (fun e => e.elim))) (checkedRow26645 h L)
    have d45 : valuation h 498 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d32 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow25894 h L)
    have d46 : valuation h 922 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d34 z).elim) (fun e => e.elim)))) (checkedRow20335 h L)
    have d47 : valuation h 1458 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d35 z).elim) (fun e => e.elim)))) (checkedRow22723 h L)
    have d48 : valuation h 747 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d37 z).elim) (fun e => e.elim))) (checkedRow19348 h L)
    have d49 : valuation h 1492 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d38 z).elim) (fun e => e.elim))) (checkedRow23026 h L)
    have d50 : valuation h 1687 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d39 z).elim) (fun e => e.elim))) (checkedRow25200 h L)
    have d51 : valuation h 1766 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d40 z).elim) (fun e => e.elim))) (checkedRow25901 h L)
    have d52 : valuation h 1787 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d40 z).elim) (fun e => e.elim))) (checkedRow26081 h L)
    have d53 : valuation h 527 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d44 z).elim) (fun e => e.elim)))) (checkedRow22393 h L)
    have d54 : valuation h 1889 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d45 z).elim) (fun e => e.elim))) (checkedRow26736 h L)
    have d55 : valuation h 545 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d47 z).elim) (fun e => e.elim)))) (checkedRow18119 h L)
    have d56 : valuation h 199 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse sign1 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d48 z).elim) (fun e => e.elim)))) (checkedRow4578 h L)
    have d57 : valuation h 445 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d7 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d51 z).elim) (fun e => e.elim)))) (checkedRow21443 h L)
    have d58 : valuation h 1396 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d54 z).elim) (fun e => e.elim)))) (checkedRow22531 h L)
    have d59 : valuation h 1331 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d55 z).elim) (fun e => e.elim))) (checkedRow22302 h L)
    have d60 : valuation h 499 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d58 z).elim) (fun e => e.elim)))) (checkedRow17469 h L)
    have d61 : valuation h 491 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d28 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d59 z).elim) (fun e => e.elim)))) (checkedRow16248 h L)
    have d62 : valuation h 1347 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d57 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d60 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16328 h L)
    have d63 : valuation h 967 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d60 z).elim) (fun e => e.elim))) (checkedRow20632 h L)
    have d64 : valuation h 1077 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d60 z).elim) (fun e => e.elim))) (checkedRow21182 h L)
    have d65 : valuation h 1164 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d61 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d52 z).elim) (fun e => e.elim)))) (checkedRow21579 h L)
    have d66 : valuation h 1864 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d62 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow22354 h L)
    have d67 : valuation h 230 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d57 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d63 z).elim) (fun e => e.elim)))) (checkedRow9898 h L)
    have d68 : valuation h 296 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d57 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d64 z).elim) (fun e => e.elim)))) (checkedRow12098 h L)
    have d69 : valuation h 407 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d6 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d65 z).elim) (fun e => e.elim)))) (checkedRow13369 h L)
    have d70 : valuation h 1324 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d66 z).elim) (fun e => e.elim))) (checkedRow22269 h L)
    have d71 : valuation h 568 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d67 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d33 z).elim) (fun e => e.elim)))) (checkedRow18283 h L)
    have d72 : valuation h 942 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d56 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d68 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow8409 h L)
    have d73 : valuation h 592 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d68 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d33 z).elim) (fun e => e.elim)))) (checkedRow18463 h L)
    have d74 : valuation h 508 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d70 z).elim) (fun e => e.elim)))) (checkedRow16419 h L)
    have d75 : valuation h 109 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d71 z).elim) (fun e => e.elim)))) (checkedRow39 h L)
    have d76 : valuation h 1665 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d72 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow20471 h L)
    have d77 : valuation h 15 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d56 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d73 z).elim) (fun e => e.elim)))) (checkedRow939 h L)
    have d78 : valuation h 843 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d74 z).elim) (fun e => e.elim))) (checkedRow19962 h L)
    have d79 : valuation h 111 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d75 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d36 z).elim) (fun e => e.elim)))) (checkedRow4894 h L)
    have d80 : valuation h 215 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d76 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow24965 h L)
    have d81 : valuation h 247 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d79 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d78 z).elim) (fun e => e.elim)))) (checkedRow5058 h L)
    have d82 : valuation h 990 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d81 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow10499 h L)
    have d83 : valuation h 1685 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d82 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow20727 h L)
    have d84 : valuation h 963 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d83 z).elim) (fun e => e.elim))) (checkedRow20602 h L)
    have d85 : valuation h 221 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d69 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d84 z).elim) (fun e => e.elim)))) (checkedRow9518 h L)
    have d86 : valuation h 566 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d85 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d43 z).elim) (fun e => e.elim)))) (checkedRow18261 h L)
    have d87 : valuation h 108 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d86 z).elim) (fun e => e.elim)))) (checkedRow29 h L)
    have d88 : valuation h 220 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d87 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d41 z).elim) (fun e => e.elim)))) (checkedRow4788 h L)
    have d89 : valuation h 564 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue bv z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow19 h L)
    have d90 : valuation h 211 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d89 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d42 z).elim) (fun e => e.elim)))) (checkedRow18237 h L)
    have d91 : valuation h 1491 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d89 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d80 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow18245 h L)
    have d92 : valuation h 216 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d89 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d49 z).elim) (fun e => e.elim)))) (checkedRow18247 h L)
    have d93 : valuation h 362 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d90 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d84 z).elim) (fun e => e.elim)))) (checkedRow9068 h L)
    have d94 : valuation h 389 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d91 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow23015 h L)
    have d95 : valuation h 1204 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d93 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d61 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow14209 h L)
    have d96 : valuation h 1799 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d94 z).elim) (fun e => e.elim))) (checkedRow26181 h L)
    have d97 : valuation h 1804 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d94 z).elim) (fun e => e.elim))) (checkedRow26211 h L)
    have d98 : valuation h 547 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d95 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d96 z).elim) (fun e => e.elim)))) (checkedRow21771 h L)
    have d99 : valuation h 1226 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d97 z).elim) (fun e => e.elim)))) (checkedRow21841 h L)
    have d100 : valuation h 1443 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d53 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d98 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow17918 h L)
    have d101 : valuation h 390 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d99 z).elim) (fun e => e.elim)))) (checkedRow14869 h L)
    have d102 : valuation h 1915 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d100 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow22682 h L)
    have d103 : valuation h 1019 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d92 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d101 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow9348 h L)
    have d104 : valuation h 1450 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d102 z).elim) (fun e => e.elim))) (checkedRow22697 h L)
    have d105 : valuation h 1700 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d103 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow20848 h L)
    have d106 : valuation h 538 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d104 z).elim) (fun e => e.elim)))) (checkedRow18049 h L)
    have d107 : valuation h 954 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d105 z).elim) (fun e => e.elim))) (checkedRow20551 h L)
    have d108 : valuation h 1105 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d106 z).elim) (fun e => e.elim))) (checkedRow21316 h L)
    have d109 : valuation h 1267 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d106 z).elim) (fun e => e.elim))) (checkedRow22048 h L)
    have d110 : valuation h 402 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d88 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d107 z).elim) (fun e => e.elim)))) (checkedRow9469 h L)
    have d111 : valuation h 313 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d74 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d108 z).elim) (fun e => e.elim)))) (checkedRow12728 h L)
    have d112 : valuation h 413 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d74 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d109 z).elim) (fun e => e.elim)))) (checkedRow15578 h L)
    have d113 : valuation h 1100 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d111 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow12699 h L)
    have d114 : valuation h 288 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d112 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d22 z).elim) (fun e => e.elim)))) (checkedRow11779 h L)
    have d115 : valuation h 1740 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d113 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow21277 h L)
    have d116 : valuation h 589 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d114 z).elim) (fun e => e.elim))) (checkedRow18442 h L)
    have d117 : valuation h 1057 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d115 z).elim) (fun e => e.elim))) (checkedRow21064 h L)
    have d118 : valuation h 198 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d77 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d116 z).elim) (fun e => e.elim)))) (checkedRow928 h L)
    have d119 : valuation h 286 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d118 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d46 z).elim) (fun e => e.elim)))) (checkedRow8309 h L)
    have d120 : valuation h 399 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d119 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d117 z).elim) (fun e => e.elim)))) (checkedRow11638 h L)
    have d121 : valuation h 1063 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d119 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d110 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow11668 h L)
    have d122 : valuation h 948 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d88 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d120 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow9439 h L)
    have d123 : valuation h 474 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d121 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow21104 h L)
    have d124 : valuation h 463 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d122 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d50 z).elim) (fun e => e.elim)))) (checkedRow20521 h L)
    have d125 : valuation h 1358 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d123 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16939 h L)
    have d126 : valuation h 1351 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d124 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d98 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16808 h L)
    have d127 : valuation h 1869 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d125 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow22383 h L)
    have d128 : valuation h 1351 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d127 z).elim) (fun e => e.elim))) (checkedRow22368 h L)
    exact trueRejectsFalse d126 d128
  | true =>
    have d0 : valuation h 449 = false :=
      (fun d => Or.elim d (fun z => z) (fun e => e.elim)) (checkedRow26847 h L)
    have d1 : valuation h 456 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun e => e.elim)))) (checkedRow16383 h L)
    have d2 : valuation h 1318 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16389 h L)
    have d3 : valuation h 351 = false :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun e => e.elim)))) (checkedRow13253 h L)
    have d4 : valuation h 1142 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow13259 h L)
    have d5 : valuation h 1850 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d2 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow22237 h L)
    have d6 : valuation h 1679 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim))) (checkedRow25115 h L)
    have d7 : valuation h 1779 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign9 z).elim) (fun e => e.elim))) (checkedRow26010 h L)
    have d8 : valuation h 1801 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun e => e.elim))) (checkedRow26194 h L)
    have d9 : valuation h 946 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d1 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d6 z).elim) (fun e => e.elim)))) (checkedRow20503 h L)
    have d10 : valuation h 444 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d5 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow26515 h L)
    have d11 : valuation h 1176 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign8 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d7 z).elim) (fun e => e.elim)))) (checkedRow21631 h L)
    have d12 : valuation h 1220 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d8 z).elim) (fun e => e.elim)))) (checkedRow21823 h L)
    have d13 : valuation h 1765 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d4 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d10 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow21441 h L)
    have d14 : valuation h 1652 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d10 z).elim) (fun e => e.elim))) (checkedRow24827 h L)
    have d15 : valuation h 352 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d11 z).elim) (fun e => e.elim)))) (checkedRow13789 h L)
    have d16 : valuation h 386 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign11 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d12 z).elim) (fun e => e.elim)))) (checkedRow14809 h L)
    have d17 : valuation h 498 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d13 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow25894 h L)
    have d18 : valuation h 902 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d3 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d14 z).elim) (fun e => e.elim)))) (checkedRow20205 h L)
    have d19 : valuation h 922 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign5 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d14 z).elim) (fun e => e.elim)))) (checkedRow20335 h L)
    have d20 : valuation h 769 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d15 z).elim) (fun e => e.elim))) (checkedRow19502 h L)
    have d21 : valuation h 1766 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d16 z).elim) (fun e => e.elim))) (checkedRow25901 h L)
    have d22 : valuation h 1889 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d17 z).elim) (fun e => e.elim))) (checkedRow26736 h L)
    have d23 : valuation h 276 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue sign2 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d18 z).elim) (fun e => e.elim)))) (checkedRow8209 h L)
    have d24 : valuation h 209 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign4 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d19 z).elim) (fun e => e.elim)))) (checkedRow8859 h L)
    have d25 : valuation h 445 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d4 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d21 z).elim) (fun e => e.elim)))) (checkedRow21443 h L)
    have d26 : valuation h 1396 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign13 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d22 z).elim) (fun e => e.elim)))) (checkedRow22531 h L)
    have d27 : valuation h 499 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue sign12 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d26 z).elim) (fun e => e.elim)))) (checkedRow17469 h L)
    have d28 : valuation h 446 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d25 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d27 z).elim) (fun e => e.elim)))) (checkedRow16324 h L)
    have d29 : valuation h 1347 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d25 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d27 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16328 h L)
    have d30 : valuation h 1864 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d29 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow22354 h L)
    have d31 : valuation h 1324 = false :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (trueRejectsFalse d30 z).elim) (fun e => e.elim))) (checkedRow22269 h L)
    have d32 : valuation h 508 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d0 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d31 z).elim) (fun e => e.elim)))) (checkedRow16419 h L)
    have d33 : valuation h 767 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse bv z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d24 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow4678 h L)
    have d34 : valuation h 210 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse bv z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d20 z).elim) (fun e => e.elim)))) (checkedRow4688 h L)
    have d35 : valuation h 343 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d33 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow19480 h L)
    have d36 : valuation h 353 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d34 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d9 z).elim) (fun e => e.elim)))) (checkedRow8979 h L)
    have d37 : valuation h 413 = true :=
      (fun d => Or.elim d (fun z => (falseRejectsTrue d35 z).elim) (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d11 z).elim) (fun e => e.elim)))) (checkedRow13429 h L)
    have d38 : valuation h 1055 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d23 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d36 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow11178 h L)
    have d39 : valuation h 1267 = true :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d37 z).elim) (fun d => Or.elim d (fun z => (trueRejectsFalse d32 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow15578 h L)
    have d40 : valuation h 459 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d38 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow21058 h L)
    have d41 : valuation h 538 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d39 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim))) (checkedRow22048 h L)
    have d42 : valuation h 487 = false :=
      (fun d => Or.elim d (fun z => (trueRejectsFalse d28 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d40 z).elim) (fun d => Or.elim d (fun z => z) (fun e => e.elim)))) (checkedRow16200 h L)
    have d43 : valuation h 487 = true :=
      (fun d => Or.elim d (fun z => z) (fun d => Or.elim d (fun z => (falseRejectsTrue d41 z).elim) (fun d => Or.elim d (fun z => (falseRejectsTrue d26 z).elim) (fun e => e.elim)))) (checkedRow17279 h L)
    exact falseRejectsTrue d42 d43

#print axioms signWord1098_impossible
end OMA.E107ReachCNF
