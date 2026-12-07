import Std

namespace MathFleet.W101.BoundaryClearance

/-- Coordinates are measured in integer cells. The lengths use half-open intervals. -/
structure Tile where
  x : Nat
  y : Nat
  w : Nat
  h : Nat

def Covers (t : Tile) (i j : Nat) : Prop :=
  t.x ≤ i ∧ i < t.x + t.w ∧ t.y ≤ j ∧ j < t.y + t.h

/-- Every board cell has exactly one owning rectangle. -/
structure Tiling (W H : Nat) (tiles : Tile → Prop) : Prop where
  inside : ∀ t, tiles t → t.x + t.w ≤ W ∧ t.y + t.h ≤ H
  positive : ∀ t, tiles t → 0 < t.w ∧ 0 < t.h
  cover : ∀ i j, i < W → j < H → ∃ t, tiles t ∧ Covers t i j
  unique : ∀ a b i j, tiles a → tiles b → Covers a i j → Covers b i j → a = b

theorem left {W H m : Nat} {tiles : Tile → Prop} (h : Tiling W H tiles)
    (wall : ∀ r, tiles r → r.x = 0 → m ≤ r.w) {t : Tile} (ht : tiles t) :
    t.x = 0 ∨ m ≤ t.x := by
  have ⟨hw, hh⟩ := h.positive t ht
  have ⟨bx, by'⟩ := h.inside t ht
  obtain ⟨r, hr, rx, rw, ry, rh⟩ := h.cover 0 t.y (by omega) (by omega)
  have rx0 : r.x = 0 := by omega
  have mw := wall r hr rx0
  by_cases hm : m ≤ t.x
  · exact Or.inr hm
  · left
    have same := h.unique t r t.x t.y ht hr
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, ry, rh⟩
    exact (congrArg Tile.x same).trans rx0

theorem right {W H m : Nat} {tiles : Tile → Prop} (h : Tiling W H tiles)
    (wall : ∀ r, tiles r → r.x + r.w = W → m ≤ r.w) {t : Tile} (ht : tiles t) :
    t.x + t.w = W ∨ t.x + t.w + m ≤ W := by
  have ⟨hw, hh⟩ := h.positive t ht
  have ⟨bx, by'⟩ := h.inside t ht
  obtain ⟨r, hr, rx, rw, ry, rh⟩ := h.cover (W-1) t.y (by omega) (by omega)
  have rb := (h.inside r hr).1
  have wallEq : r.x + r.w = W := by omega
  have mw := wall r hr wallEq
  by_cases hm : t.x + t.w + m ≤ W
  · exact Or.inr hm
  · left
    have same := h.unique t r (t.x+t.w-1) t.y ht hr
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, ry, rh⟩
    exact (congrArg (fun a : Tile => a.x+a.w) same).trans wallEq

theorem bottom {W H m : Nat} {tiles : Tile → Prop} (h : Tiling W H tiles)
    (wall : ∀ r, tiles r → r.y = 0 → m ≤ r.h) {t : Tile} (ht : tiles t) :
    t.y = 0 ∨ m ≤ t.y := by
  have ⟨hw, hh⟩ := h.positive t ht
  have ⟨bx, by'⟩ := h.inside t ht
  obtain ⟨r, hr, rx, rw, ry, rh⟩ := h.cover t.x 0 (by omega) (by omega)
  have ry0 : r.y = 0 := by omega
  have mh := wall r hr ry0
  by_cases hm : m ≤ t.y
  · exact Or.inr hm
  · left
    have same := h.unique t r t.x t.y ht hr
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨rx, rw, by omega, by omega⟩
    exact (congrArg Tile.y same).trans ry0

theorem top {W H m : Nat} {tiles : Tile → Prop} (h : Tiling W H tiles)
    (wall : ∀ r, tiles r → r.y + r.h = H → m ≤ r.h) {t : Tile} (ht : tiles t) :
    t.y + t.h = H ∨ t.y + t.h + m ≤ H := by
  have ⟨hw, hh⟩ := h.positive t ht
  have ⟨bx, by'⟩ := h.inside t ht
  obtain ⟨r, hr, rx, rw, ry, rh⟩ := h.cover t.x (H-1) (by omega) (by omega)
  have rb := (h.inside r hr).2
  have wallEq : r.y + r.h = H := by omega
  have mh := wall r hr wallEq
  by_cases hm : t.y + t.h + m ≤ H
  · exact Or.inr hm
  · left
    have same := h.unique t r t.x (t.y+t.h-1) ht hr
      ⟨by omega, by omega, by omega, by omega⟩
      ⟨rx, rw, by omega, by omega⟩
    exact (congrArg (fun a : Tile => a.y+a.h) same).trans wallEq

end MathFleet.W101.BoundaryClearance

#print axioms MathFleet.W101.BoundaryClearance.left
#print axioms MathFleet.W101.BoundaryClearance.right
#print axioms MathFleet.W101.BoundaryClearance.bottom
#print axioms MathFleet.W101.BoundaryClearance.top
