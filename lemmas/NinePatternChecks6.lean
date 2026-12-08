import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private theorem row96 : chunk 96 = true := by decide +kernel
private theorem row97 : chunk 97 = true := by decide +kernel
private theorem row98 : chunk 98 = true := by decide +kernel
private theorem row99 : chunk 99 = true := by decide +kernel
private theorem row100 : chunk 100 = true := by decide +kernel
private theorem row101 : chunk 101 = true := by decide +kernel
private theorem row102 : chunk 102 = true := by decide +kernel
private theorem row103 : chunk 103 = true := by decide +kernel
private theorem row104 : chunk 104 = true := by decide +kernel
private theorem row105 : chunk 105 = true := by decide +kernel
private theorem row106 : chunk 106 = true := by decide +kernel
private theorem row107 : chunk 107 = true := by decide +kernel
private theorem row108 : chunk 108 = true := by decide +kernel
private theorem row109 : chunk 109 = true := by decide +kernel
private theorem row110 : chunk 110 = true := by decide +kernel
private theorem row111 : chunk 111 = true := by decide +kernel

theorem band6 (i : Nat) (hi : i < 16) : chunk (96+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row96
  · subst i; exact row97
  · subst i; exact row98
  · subst i; exact row99
  · subst i; exact row100
  · subst i; exact row101
  · subst i; exact row102
  · subst i; exact row103
  · subst i; exact row104
  · subst i; exact row105
  · subst i; exact row106
  · subst i; exact row107
  · subst i; exact row108
  · subst i; exact row109
  · subst i; exact row110
  · subst i; exact row111

end SquareAdditiveSearch.NinePatterns
