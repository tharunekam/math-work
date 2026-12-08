import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row64 : chunk 64 = true := by decide +kernel
private theorem row65 : chunk 65 = true := by decide +kernel
private theorem row66 : chunk 66 = true := by decide +kernel
private theorem row67 : chunk 67 = true := by decide +kernel
private theorem row68 : chunk 68 = true := by decide +kernel
private theorem row69 : chunk 69 = true := by decide +kernel
private theorem row70 : chunk 70 = true := by decide +kernel
private theorem row71 : chunk 71 = true := by decide +kernel
private theorem row72 : chunk 72 = true := by decide +kernel
private theorem row73 : chunk 73 = true := by decide +kernel
private theorem row74 : chunk 74 = true := by decide +kernel
private theorem row75 : chunk 75 = true := by decide +kernel
private theorem row76 : chunk 76 = true := by decide +kernel
private theorem row77 : chunk 77 = true := by decide +kernel
private theorem row78 : chunk 78 = true := by decide +kernel
private theorem row79 : chunk 79 = true := by decide +kernel

theorem band4 (i : Nat) (hi : i < 16) : chunk (64+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row64
  · subst i; exact row65
  · subst i; exact row66
  · subst i; exact row67
  · subst i; exact row68
  · subst i; exact row69
  · subst i; exact row70
  · subst i; exact row71
  · subst i; exact row72
  · subst i; exact row73
  · subst i; exact row74
  · subst i; exact row75
  · subst i; exact row76
  · subst i; exact row77
  · subst i; exact row78
  · subst i; exact row79

end SquareAdditiveSearch.NinePatterns
