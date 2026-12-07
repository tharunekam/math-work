import Mathlib

namespace W101.PairedOblongs

private structure Piece where
  k : Nat
  x : Nat
  y : Nat
  w : Nat
  h : Nat
deriving DecidableEq

private def valid (side : Nat) (pieces : List Piece) : Prop :=
  (pieces.map Piece.k).Nodup ∧
  (pieces.map (fun p => p.w * p.h)).sum = side * side ∧
  (∀ p ∈ pieces, 0 < p.k ∧ min p.w p.h = p.k ∧ max p.w p.h = p.k + 1 ∧
    p.x + p.w ≤ side ∧ p.y + p.h ≤ side) ∧
  pieces.Pairwise (fun p q => p.x + p.w ≤ q.x ∨ q.x + q.w ≤ p.x ∨
    p.y + p.h ≤ q.y ∨ q.y + q.h ≤ p.y)

private instance (side : Nat) (pieces : List Piece) : Decidable (valid side pieces) := by
  unfold valid
  infer_instance

private def square68 : List Piece := [
  ⟨25, 0, 0, 25, 26⟩,
  ⟨26, 25, 0, 27, 26⟩,
  ⟨15, 52, 0, 16, 15⟩,
  ⟨16, 52, 15, 16, 17⟩,
  ⟨19, 0, 26, 19, 20⟩,
  ⟨20, 19, 26, 21, 20⟩,
  ⟨5, 40, 26, 5, 6⟩,
  ⟨6, 45, 26, 7, 6⟩,
  ⟨13, 40, 32, 13, 14⟩,
  ⟨14, 53, 32, 15, 14⟩,
  ⟨21, 0, 46, 21, 22⟩,
  ⟨22, 21, 46, 23, 22⟩,
  ⟨11, 44, 46, 11, 12⟩,
  ⟨12, 55, 46, 13, 12⟩,
  ⟨9, 44, 58, 9, 10⟩,
  ⟨10, 53, 58, 11, 10⟩,
  ⟨3, 64, 58, 4, 3⟩,
  ⟨4, 64, 61, 4, 5⟩,
  ⟨1, 64, 66, 1, 2⟩,
  ⟨2, 65, 66, 3, 2⟩
]

theorem square68_verified : valid 68 square68 := by decide +kernel

#print axioms square68_verified

private def square72 : List Piece := [
  ⟨35, 0, 0, 35, 36⟩,
  ⟨36, 35, 0, 37, 36⟩,
  ⟨19, 0, 36, 19, 20⟩,
  ⟨20, 19, 36, 21, 20⟩,
  ⟨13, 40, 36, 14, 13⟩,
  ⟨14, 40, 49, 14, 15⟩,
  ⟨17, 54, 36, 18, 17⟩,
  ⟨18, 54, 53, 18, 19⟩,
  ⟨15, 0, 56, 15, 16⟩,
  ⟨16, 15, 56, 17, 16⟩,
  ⟨3, 32, 56, 3, 4⟩,
  ⟨4, 35, 56, 5, 4⟩,
  ⟨5, 32, 60, 6, 5⟩,
  ⟨6, 32, 65, 6, 7⟩,
  ⟨1, 38, 60, 2, 1⟩,
  ⟨2, 38, 61, 2, 3⟩,
  ⟨7, 38, 64, 7, 8⟩,
  ⟨8, 45, 64, 9, 8⟩
]

theorem square72_verified : valid 72 square72 := by decide +kernel

#print axioms square72_verified

private def square96 : List Piece := [
  ⟨1, 0, 0, 1, 2⟩,
  ⟨2, 1, 0, 3, 2⟩,
  ⟨9, 4, 0, 9, 10⟩,
  ⟨10, 13, 0, 11, 10⟩,
  ⟨21, 24, 0, 21, 22⟩,
  ⟨22, 45, 0, 23, 22⟩,
  ⟨27, 68, 0, 28, 27⟩,
  ⟨28, 68, 27, 28, 29⟩,
  ⟨3, 0, 2, 4, 3⟩,
  ⟨4, 0, 5, 4, 5⟩,
  ⟨11, 0, 10, 11, 12⟩,
  ⟨12, 11, 10, 13, 12⟩,
  ⟨33, 0, 22, 33, 34⟩,
  ⟨34, 33, 22, 35, 34⟩,
  ⟨7, 0, 56, 7, 8⟩,
  ⟨8, 7, 56, 9, 8⟩,
  ⟨39, 16, 56, 39, 40⟩,
  ⟨40, 55, 56, 41, 40⟩,
  ⟨15, 0, 64, 16, 15⟩,
  ⟨16, 0, 79, 16, 17⟩
]

theorem square96_verified : valid 96 square96 := by decide +kernel

#print axioms square96_verified

end W101.PairedOblongs
