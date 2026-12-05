import MathFleet.W406.PositiveReflection

/-! Literal use of the reflected one-step rule for W114's initial 43 witness,
its 47 child, and the closed 113 child. The initial packet is Git blob
ba21e52a2d5c7a0ef4aee9cd9ae2134de20438b9. -/
namespace MathFleet.W406.PositiveReflectionRows
open MathFleet.W114 PositiveNat

private abbrev comp := ZeroThree.compositeTest
private def factors43 := [13,19,31,43]
private def p43 : Prices := ⟨128,512,13,16777216,176603,[65665,223697,65665,65665]⟩
def expected43 : List Child :=
  [(47,1,268435456,[13,19,31,43,47]),(61,2,33554432,[13,19,43,61]),
   (71,0,134217728,[13,19,31,43,71]),(103,2,134217728,[19,31,43,103]),
   (113,1,33554432,[13,31,43,113]),(127,2,2147483648,[13,19,31,43,127])]
private def factors47 := [13,19,31,43,47]
private def p47 : Prices := ⟨128,1024,13,16777216,176603,[32801,223697,33894,32801,44740]⟩
def expected47 : List Child :=
  [(61,1,536870912,[13,19,43,47,61]),(103,1,2147483648,[19,31,43,47,103]),
   (113,0,536870912,[13,31,43,47,113]),(127,1,34359738368,[13,19,31,43,47,127])]
private def p113 : Prices := ⟨114,912,7,16777216,176603,[36833,36833,36833,36833]⟩

set_option maxRecDepth 131072
set_option maxHeartbeats 100000000

theorem row43 : check comp 43 2 16777216 factors43 p43 = true ∧
    children comp 43 2 16777216 factors43 128 = expected43 := by decide +kernel

theorem row47 : check comp 47 1 268435456 factors47 p47 = true ∧
    children comp 47 1 268435456 factors47 128 = expected47 := by decide +kernel

theorem row113 : check comp 113 1 33554432 [13,31,43,113] p113 = true ∧
    children comp 113 1 33554432 [13,31,43,113] 114 = [] := by decide +kernel

theorem step43 {l : ℕ}
    (sub : ∀ t ∈ expected43, Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) 43 2 16777216 ([13,19,31,43] : List ℕ).toFinset := by
  apply PositiveReflection.derive (xs := factors43) (p := p43) row43.1
  simpa only [show p43.cutoff = 128 from rfl, row43.2] using sub

theorem step47 {l : ℕ}
    (sub : ∀ t ∈ expected47, Derives l t.1 t.2.1 t.2.2.1 t.2.2.2.toFinset) :
    Derives (l+1) 47 1 268435456 ([13,19,31,43,47] : List ℕ).toFinset := by
  apply PositiveReflection.derive (xs := factors47) (p := p47) row47.1
  simpa only [show p47.cutoff = 128 from rfl, row47.2] using sub

theorem closes113 (l : ℕ) :
    Derives (l+1) 113 1 33554432 ([13,31,43,113] : List ℕ).toFinset := by
  apply PositiveReflection.derive row113.1
  rw [show p113.cutoff = 114 from rfl, row113.2]
  simp

end MathFleet.W406.PositiveReflectionRows
