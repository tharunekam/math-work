import lemmas.NinePatternData

namespace SquareAdditiveSearch.NinePatterns

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private def point (i : Nat) : Bool :=
  (decide (400 ≤ i) || ruleSound (ruleAt i)) &&
    (decide (256 ≤ i) || (countAt i && blankAt i && (cover i == ProjectiveMasks.full)))

private theorem packFour (k : Nat) (a : point (4*k) = true)
    (b : point (4*k+1) = true) (c : point (4*k+2) = true) (d : point (4*k+3) = true) :
    chunk k = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have bound := List.mem_range.mp ht
  have eq : t=0 ∨ t=1 ∨ t=2 ∨ t=3 := by omega
  rcases eq with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

private theorem row48 : chunk 48 = true := by decide +kernel
private theorem row49 : chunk 49 = true := by decide +kernel
private theorem row50 : chunk 50 = true := by decide +kernel
private theorem row51 : chunk 51 = true := by decide +kernel
private theorem row52 : chunk 52 = true := by decide +kernel
private theorem row53 : chunk 53 = true := by decide +kernel
private theorem point216 : point 216 = true := by decide +kernel
private theorem point217 : point 217 = true := by decide +kernel
private theorem point218 : point 218 = true := by decide +kernel
private theorem point219 : point 219 = true := by decide +kernel
private theorem row54 : chunk 54 = true := packFour 54 point216 point217 point218 point219
private theorem row55 : chunk 55 = true := by decide +kernel
private theorem row56 : chunk 56 = true := by decide +kernel
private theorem point228 : point 228 = true := by decide +kernel
private theorem point229 : point 229 = true := by decide +kernel
private theorem point230 : point 230 = true := by decide +kernel
private theorem point231 : point 231 = true := by decide +kernel
private theorem row57 : chunk 57 = true := packFour 57 point228 point229 point230 point231
private theorem row58 : chunk 58 = true := by decide +kernel
private theorem row59 : chunk 59 = true := by decide +kernel
private theorem row60 : chunk 60 = true := by decide +kernel
private theorem row61 : chunk 61 = true := by decide +kernel
private theorem row62 : chunk 62 = true := by decide +kernel
private theorem row63 : chunk 63 = true := by decide +kernel

theorem band3 (i : Nat) (hi : i < 16) : chunk (48+i) = true := by
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst i; exact row48
  · subst i; exact row49
  · subst i; exact row50
  · subst i; exact row51
  · subst i; exact row52
  · subst i; exact row53
  · subst i; exact row54
  · subst i; exact row55
  · subst i; exact row56
  · subst i; exact row57
  · subst i; exact row58
  · subst i; exact row59
  · subst i; exact row60
  · subst i; exact row61
  · subst i; exact row62
  · subst i; exact row63

end SquareAdditiveSearch.NinePatterns
