import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row0 : chunk 0 = true := by decide +kernel
private theorem row1 : chunk 1 = true := by decide +kernel
private theorem row2 : chunk 2 = true := by decide +kernel
private theorem row3 : chunk 3 = true := by decide +kernel
private theorem row4 : chunk 4 = true := by decide +kernel
private theorem row5 : chunk 5 = true := by decide +kernel
private theorem row6 : chunk 6 = true := by decide +kernel
private theorem row7 : chunk 7 = true := by decide +kernel
private theorem row8 : chunk 8 = true := by decide +kernel
private theorem row9 : chunk 9 = true := by decide +kernel
private theorem row10 : chunk 10 = true := by decide +kernel
private theorem row11 : chunk 11 = true := by decide +kernel
private theorem row12 : chunk 12 = true := by decide +kernel
private theorem row13 : chunk 13 = true := by decide +kernel
private theorem row14 : chunk 14 = true := by decide +kernel
private theorem row15 : chunk 15 = true := by decide +kernel

theorem band0 (i : Nat) (hi : i < 16) : chunk (0+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row0
  · subst i; exact row1
  · subst i; exact row2
  · subst i; exact row3
  · subst i; exact row4
  · subst i; exact row5
  · subst i; exact row6
  · subst i; exact row7
  · subst i; exact row8
  · subst i; exact row9
  · subst i; exact row10
  · subst i; exact row11
  · subst i; exact row12
  · subst i; exact row13
  · subst i; exact row14
  · subst i; exact row15

end SquareAdditiveSearch.NinePatterns
