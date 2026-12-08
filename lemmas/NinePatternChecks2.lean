import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row32 : chunk 32 = true := by decide +kernel
private theorem row33 : chunk 33 = true := by decide +kernel
private theorem row34 : chunk 34 = true := by decide +kernel
private theorem row35 : chunk 35 = true := by decide +kernel
private theorem row36 : chunk 36 = true := by decide +kernel
private theorem row37 : chunk 37 = true := by decide +kernel
private theorem row38 : chunk 38 = true := by decide +kernel
private theorem row39 : chunk 39 = true := by decide +kernel
private theorem row40 : chunk 40 = true := by decide +kernel
private theorem row41 : chunk 41 = true := by decide +kernel
private theorem row42 : chunk 42 = true := by decide +kernel
private theorem row43 : chunk 43 = true := by decide +kernel
private theorem row44 : chunk 44 = true := by decide +kernel
private theorem row45 : chunk 45 = true := by decide +kernel
private theorem row46 : chunk 46 = true := by decide +kernel
private theorem row47 : chunk 47 = true := by decide +kernel

theorem band2 (i : Nat) (hi : i < 16) : chunk (32+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row32
  · subst i; exact row33
  · subst i; exact row34
  · subst i; exact row35
  · subst i; exact row36
  · subst i; exact row37
  · subst i; exact row38
  · subst i; exact row39
  · subst i; exact row40
  · subst i; exact row41
  · subst i; exact row42
  · subst i; exact row43
  · subst i; exact row44
  · subst i; exact row45
  · subst i; exact row46
  · subst i; exact row47

end SquareAdditiveSearch.NinePatterns
