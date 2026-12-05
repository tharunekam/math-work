import FastGeometry

namespace W40SplitCases
open W40PackedBoard W40Coloring W40Rules W40Bridge

def Concludes (f s : Bool) (cube : List Lit) : Prop := ∀ {h : Coloring}, Packet h →
  UnitsHold h (W40Cases.unitsFor f s) → (∀ l ∈ cube, denseValue h l.1 = l.2) → Outcome h

theorem join {f s : Bool} {cube : List Lit} (k : Nat)
    (yes : Concludes f s ((k,true)::cube))
    (no : Concludes f s ((k,false)::cube)) : Concludes f s cube := by
  intro h hp hu path
  have hpath : ∀ l ∈ (k,denseValue h k)::cube, denseValue h l.1 = l.2 := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | ht
    · rfl
    · exact path l ht
  cases sign : denseValue h k with
  | true => exact yes hp hu (by simpa [sign] using hpath)
  | false => exact no hp hu (by simpa [sign] using hpath)

end W40SplitCases
#print axioms W40SplitCases.join
