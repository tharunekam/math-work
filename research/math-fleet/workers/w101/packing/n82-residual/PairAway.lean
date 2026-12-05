import Init

namespace W101ThinBoundary

structure Band where
  w : Nat
  h : Nat
  y : Nat

def widthAt (b : Band) (j : Nat) : Nat :=
  if b.y ≤ j ∧ j < b.y + b.h then b.w else 0

def rowTotal (pieces : List Band) (j : Nat) : Nat :=
  (pieces.map (fun b => widthAt b j)).sum

/-- Before row M, a tile at least M high which meets the bottom never ends.
Every later tile contributes either zero or at least M to the new width. -/
theorem large_growth (M j : Nat) (hj : j < M) (bs : List Band)
    (large : ∀ b ∈ bs, M ≤ b.w ∧ M ≤ b.h) :
    rowTotal bs j = rowTotal bs 0 ∨ rowTotal bs 0 + M ≤ rowTotal bs j := by
  induction bs with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    have hb := large b (by simp)
    have hs := ih (fun c hc => large c (by simp [hc]))
    have one : widthAt b j = widthAt b 0 ∨ widthAt b 0 + M ≤ widthAt b j := by
      by_cases bottom : b.y = 0
      · left
        simp [widthAt, bottom, show j < b.h by omega, show 0 < b.h by omega]
      · have h0 : widthAt b 0 = 0 := by simp [widthAt, show ¬ b.y ≤ 0 by omega]
        rw [h0]
        unfold widthAt
        split <;> omega
    have cons (k : Nat) : rowTotal (b :: bs) k = widthAt b k + rowTotal bs k := by
      simp [rowTotal]
    rw [cons, cons]
    rcases hs with h | h <;> rcases one with h' | h' <;> omega

private theorem alone (a b : Band) (M : Nat) (a0 : a.y = 0) (b0 : b.y ≠ 0)
    (wa : 0 < a.w) (ha : 0 < a.h) (smallw : a.w < M) (smallh : a.h < M)
    (together : a.w = b.w → a.h + b.h < M)
    (gap : ∀ j < M,
      widthAt a j + widthAt b j = widthAt a 0 + widthAt b 0 ∨
      widthAt a j + widthAt b j + M ≤ widthAt a 0 + widthAt b 0) : False := by
  have first : widthAt a 0 = a.w := by simp [widthAt, a0, ha]
  have other : widthAt b 0 = 0 := by simp [widthAt, show ¬ b.y ≤ 0 by omega]
  have constant (j : Nat) (hj : j < M) : widthAt a j + widthAt b j = a.w := by
    have g := gap j hj
    rw [first, other] at g
    omega
  have endA : widthAt a a.h = 0 := by simp [widthAt, a0]
  have fill := constant a.h smallh
  rw [endA, Nat.zero_add] at fill
  have active : b.y ≤ a.h ∧ a.h < b.y + b.h := by
    by_cases h : b.y ≤ a.h ∧ a.h < b.y + b.h
    · exact h
    · simp [widthAt, h] at fill
      omega
  have eq : a.w = b.w := by simpa [widthAt, active] using fill.symm
  have inside := together eq
  let j := a.h + b.h
  have atTop := constant j inside
  have ea : widthAt a j = 0 := by
    have doneA : ¬ j < a.y + a.h := by dsimp [j]; omega
    simp [widthAt, doneA]
  have eb : widthAt b j = 0 := by
    simp [widthAt, show ¬ j < b.y + b.h by dsimp [j]; omega]
  rw [ea, eb] at atTop
  omega

/-- An isolated adjacent pair u×(u+1), (u+1)×(u+2) cannot meet a boundary
when every other tile has both dimensions at least 2u+3. The hypothesis is
the width identity on each of the first 2u+3 horizontal rows. -/
theorem pair_away (u B : Nat) (hu : 0 < u) (a b : Band) (largePieces : List Band)
    (sa : (a.w = u ∧ a.h = u+1) ∨ (a.w = u+1 ∧ a.h = u))
    (sb : (b.w = u+1 ∧ b.h = u+2) ∨ (b.w = u+2 ∧ b.h = u+1))
    (large : ∀ x ∈ largePieces, 2*u+3 ≤ x.w ∧ 2*u+3 ≤ x.h)
    (full : ∀ j < 2*u+3, widthAt a j + widthAt b j + rowTotal largePieces j = B) :
    0 < a.y ∧ 0 < b.y := by
  let M := 2*u+3
  have g (j : Nat) (hj : j < M) :
      widthAt a j + widthAt b j = widthAt a 0 + widthAt b 0 ∨
      widthAt a j + widthAt b j + M ≤ widthAt a 0 + widthAt b 0 := by
    have := large_growth M j hj largePieces large
    have := full 0 (by omega)
    have := full j hj
    omega
  have pos : 0 < a.w ∧ 0 < a.h ∧ 0 < b.w ∧ 0 < b.h := by
    rcases sa with h|h <;> rcases sb with h'|h' <;> omega
  have small : a.w < M ∧ b.w < M ∧ a.h < M ∧ b.h < M := by
    dsimp [M]
    rcases sa with h|h <;> rcases sb with h'|h' <;> omega
  have equalWidth : a.w = b.w → a.h + b.h < M := by
    dsimp [M]
    rcases sa with h|h <;> rcases sb with h'|h' <;> omega
  by_cases a0 : a.y = 0 <;> by_cases b0 : b.y = 0
  · exfalso
    have ba : widthAt a 0 = a.w := by simp [widthAt, a0, pos.2.1]
    have bb : widthAt b 0 = b.w := by simp [widthAt, b0, pos.2.2.2]
    have ga := g a.h small.2.2.1
    have gb := g b.h small.2.2.2
    rw [ba, bb] at ga gb
    simp [widthAt, a0, b0] at ga gb
    by_cases ab : a.h < b.h
    · simp [ab] at ga
      omega
    · by_cases ba' : b.h < a.h
      · simp [ba'] at gb
        omega
      · have e : a.h = b.h := by omega
        have low : a.w + b.w < M := by
          dsimp [M]
          rcases sa with h|h <;> rcases sb with h'|h' <;> omega
        simp [ab] at ga
        omega
  · exact (alone a b M a0 b0 pos.1 pos.2.1 small.1 small.2.2.1 equalWidth g).elim
  · have swapped (j : Nat) (hj : j < M) := g j hj
    apply False.elim
    apply alone b a M b0 a0 pos.2.2.1 pos.2.2.2 small.2.1 small.2.2.2
    · intro e
      have := equalWidth e.symm
      omega
    · intro j hj
      have := swapped j hj
      omega
  · omega

#print axioms large_growth
#print axioms pair_away

end W101ThinBoundary

