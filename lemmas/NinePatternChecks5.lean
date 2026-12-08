import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row80 : chunk 80 = true := by decide +kernel
private theorem row81 : chunk 81 = true := by decide +kernel
private theorem row82 : chunk 82 = true := by decide +kernel
private theorem row83 : chunk 83 = true := by decide +kernel
private theorem row84 : chunk 84 = true := by decide +kernel
private theorem row85 : chunk 85 = true := by decide +kernel
private theorem row86 : chunk 86 = true := by decide +kernel
private theorem row87 : chunk 87 = true := by decide +kernel
private theorem row88 : chunk 88 = true := by decide +kernel
private theorem row89 : chunk 89 = true := by decide +kernel
private theorem row90 : chunk 90 = true := by decide +kernel
private theorem row91 : chunk 91 = true := by decide +kernel
private theorem row92 : chunk 92 = true := by decide +kernel
private theorem row93 : chunk 93 = true := by decide +kernel
private theorem row94 : chunk 94 = true := by decide +kernel
private theorem row95 : chunk 95 = true := by decide +kernel

theorem band5 (i : Nat) (hi : i < 16) : chunk (80+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row80
  · subst i; exact row81
  · subst i; exact row82
  · subst i; exact row83
  · subst i; exact row84
  · subst i; exact row85
  · subst i; exact row86
  · subst i; exact row87
  · subst i; exact row88
  · subst i; exact row89
  · subst i; exact row90
  · subst i; exact row91
  · subst i; exact row92
  · subst i; exact row93
  · subst i; exact row94
  · subst i; exact row95

end SquareAdditiveSearch.NinePatterns
