import LocalObstructions

namespace PentominoCornerCrop

open PentominoCornerPairs

structure Tile where
  row : Nat
  col : Nat
  a : Nat
  b : Nat
  deriving DecidableEq

def covers (t : Tile) (p : Point) : Prop := Hits t.row t.col t.a t.b p

/-- Tiles use the row, column, horizontal-arm bit and vertical-arm bit order
of the physical CNF. Tiles that miss every mandatory cell are excluded. -/
def candidates (d : Nat) : List Tile :=
  ((List.range d).flatMap fun row =>
   (List.range d).flatMap fun col =>
   ([0, 1] : List Nat).flatMap fun a =>
   ([0, 1] : List Nat).map fun b => Tile.mk row col a b).filter fun t =>
     decide (t.row + 2*t.a < d ∨ t.col + 2*t.b < d)

theorem touches_core_iff {d : Nat} {t : Tile} (hi : t.row < d) (hj : t.col < d) :
    (∃ p : Point, p.1 < d ∧ p.2 < d ∧ covers t p) ↔
      t.row + 2*t.a < d ∨ t.col + 2*t.b < d := by
  constructor
  · rintro ⟨p,hx,hy,hit⟩
    rcases hit with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  · rintro (h | h)
    · exact ⟨(t.row+2*t.a,t.col),h,hj,Or.inl ⟨rfl,Nat.le_refl _,by omega⟩⟩
    · exact ⟨(t.row,t.col+2*t.b),hi,h,Or.inr ⟨rfl,Nat.le_refl _,by omega⟩⟩

theorem excluded_anchors {d : Nat} {t : Tile} (hi : t.row < d) (hj : t.col < d)
    (ha : t.a ≤ 1) (hb : t.b ≤ 1) :
    (¬ ∃ p : Point, p.1 < d ∧ p.2 < d ∧ covers t p) ↔
      t.a = 1 ∧ t.b = 1 ∧ d ≤ t.row+2 ∧ d ≤ t.col+2 := by
  rw [touches_core_iff hi hj]
  omega

/-- Two extra rows and columns contain every point shared by candidate tiles,
including conflict points outside the mandatory square. -/
theorem margin_contains {d : Nat} {t : Tile} {p : Point}
    (hi : t.row < d) (hj : t.col < d) (ha : t.a ≤ 1) (hb : t.b ≤ 1)
    (hp : covers t p) : p.1 < d+2 ∧ p.2 < d+2 := by
  rcases hp with ⟨hrow,_,hcol⟩ | ⟨hcol,_,hrow⟩ <;> omega

theorem nine_candidates : (candidates 9).length = 320 := by decide +kernel
theorem fifteen_candidates : (candidates 15).length = 896 := by decide +kernel

end PentominoCornerCrop

#print axioms PentominoCornerCrop.excluded_anchors
#print axioms PentominoCornerCrop.fifteen_candidates
