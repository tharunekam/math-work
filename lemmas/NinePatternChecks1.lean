import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row16 : chunk 16 = true := by decide +kernel
private theorem row17 : chunk 17 = true := by decide +kernel
private theorem row18 : chunk 18 = true := by decide +kernel
private theorem row19 : chunk 19 = true := by decide +kernel
private theorem row20 : chunk 20 = true := by decide +kernel
private theorem row21 : chunk 21 = true := by decide +kernel
private theorem row22 : chunk 22 = true := by decide +kernel
private theorem row23 : chunk 23 = true := by decide +kernel
private theorem row24 : chunk 24 = true := by decide +kernel
private theorem row25 : chunk 25 = true := by decide +kernel
private theorem row26 : chunk 26 = true := by decide +kernel
private theorem row27 : chunk 27 = true := by decide +kernel
private theorem row28 : chunk 28 = true := by decide +kernel
private theorem row29 : chunk 29 = true := by decide +kernel
private theorem row30 : chunk 30 = true := by decide +kernel
private theorem row31 : chunk 31 = true := by decide +kernel

theorem band1 (i : Nat) (hi : i < 16) : chunk (16+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row16
  · subst i; exact row17
  · subst i; exact row18
  · subst i; exact row19
  · subst i; exact row20
  · subst i; exact row21
  · subst i; exact row22
  · subst i; exact row23
  · subst i; exact row24
  · subst i; exact row25
  · subst i; exact row26
  · subst i; exact row27
  · subst i; exact row28
  · subst i; exact row29
  · subst i; exact row30
  · subst i; exact row31

end SquareAdditiveSearch.NinePatterns
