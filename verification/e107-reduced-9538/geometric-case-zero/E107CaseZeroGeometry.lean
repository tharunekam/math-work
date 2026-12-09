import Init

namespace OMA.E107ReachBridge

abbrev Point := Fin 16
abbrev Small := Fin 15
abbrev Table := Point → Point → Point → Bool
abbrev Prefix := Small → Small → Small → Bool
abbrev Pair := Small × Small

def Packet (x y z w : Bool) : Prop :=
  (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)
def Quad (h : Table) (s : Bool) (a c d : Point) : Prop :=
  ∃ b, a < b ∧ b < c ∧ c < d ∧ h a b c = s ∧ h b c d = s

def Five (h : Table) (s : Bool) (a d e : Point) : Prop :=
  ∃ b c, a < b ∧ b < c ∧ c < d ∧ d < e ∧ h a b c = s ∧ h b c d = s ∧ h c d e = s

def Six (h : Table) (s : Bool) (a e f : Point) : Prop :=
  ∃ b c d, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    h a b c = s ∧ h b c d = s ∧ h c d e = s ∧ h d e f = s

structure Laws (h : Table) : Prop where
  packet {a b c d : Point} : a < b → b < c → c < d →
    Packet (h a b c) (h a b d) (h a c d) (h b c d)
  noPos {a d e : Point} : Five h true a d e → False
  noNeg {a e f : Point} : Six h false a e f → False
  apart44 {a c d z : Point} : Quad h true a c z → Quad h false a d z → False
  apart35 {a b d z : Point} : a < b → b < z → h a b z = true → Five h false a d z → False
  central : h 6 7 8 = true ∧ h 6 7 9 = true ∧ h 6 8 9 = false ∧ h 7 8 9 = false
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

namespace OMA.E107CaseZero
open OMA.E107ReachBridge

/-- The five unit assumptions consumed by the case-zero proof. -/
def FiveFalse (h : Table) : Prop :=
  h 3 4 5 = false ∧ h 4 5 6 = false ∧ h 5 6 7 = false ∧
  h 8 9 10 = false ∧ h 9 10 11 = false

/-- A negative five-chain ending in (d,e) and one starting at d and ending
at a later f force opposite signs on the shared triple (d,e,f). -/
theorem incompatible_fives_of_laws {h : Table} (L : Laws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  obtain ⟨b,c,hab,hbc,hcd,hde,h₁,h₂,h₃⟩ := first
  cases pivot : h d e f with
  | false => exact L.noNeg (show Six h false a e f from
      ⟨b,c,d,hab,hbc,hcd,hde,hef,h₁,h₂,h₃,pivot⟩)
  | true => exact L.apart35 hde hef pivot second

theorem incompatible_fives_of_row_laws {h : Table} (L : RowLaws h) {a d e t f : Point}
    (first : Five h false a d e) (second : Five h false d t f) (hef : e < f) : False := by
  have trueSign := L.zStop first hef
  obtain ⟨_,_,_,_,_,hde,_⟩ := first
  have falseSign := L.zNoTurn second hde hef
  exact Bool.noConfusion (trueSign.symm.trans falseSign)

private theorem chains_of_five_false {h : Table} (central : h 6 8 9 = false)
    (hs : FiveFalse h) : Five h false 3 6 7 ∧ Five h false 6 10 11 := by
  obtain ⟨s3, s4, s5, s8, s9⟩ := hs
  exact ⟨⟨4,5,by decide,by decide,by decide,by decide,s3,s4,s5⟩,
    ⟨8,9,by decide,by decide,by decide,by decide,central,s8,s9⟩⟩

theorem laws_refute {h : Table} (L : Laws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_laws L left right (by decide)

theorem row_laws_refute {h : Table} (L : RowLaws h) (hs : FiveFalse h) : False := by
  obtain ⟨left,right⟩ := chains_of_five_false L.central.2.2.1 hs
  exact incompatible_fives_of_row_laws L left right (by decide)

/-- The seven original signed DIMACS clauses are individually explicit. -/
theorem seven_clauses_refute (v : Nat → Prop)
    (avoid : ¬ v 1850 ∨ ¬ v 444)
    (stop : ¬ v 1707 ∨ v 444)
    (extendR : ¬ v 1318 ∨ v 526 ∨ v 1850)
    (extendL : ¬ v 1032 ∨ v 396 ∨ v 1707)
    (startR : v 449 ∨ v 505 ∨ v 1318)
    (startL : v 275 ∨ v 341 ∨ v 1032)
    (central : ¬ v 449)
    (u3 : ¬ v 275) (u4 : ¬ v 341) (u5 : ¬ v 396) (u8 : ¬ v 505) (u9 : ¬ v 526) :
    False := by
  have left := (startL.resolve_left u3).resolve_left u4
  have right := (startR.resolve_left central).resolve_left u8
  have grownL := (extendL.resolve_left (fun hn => hn left)).resolve_left u5
  have grownR := (extendR.resolve_left (fun hn => hn right)).resolve_left u9
  exact (avoid.resolve_left (fun hn => hn grownR)) (stop.resolve_left (fun hn => hn grownL))

end OMA.E107CaseZero

