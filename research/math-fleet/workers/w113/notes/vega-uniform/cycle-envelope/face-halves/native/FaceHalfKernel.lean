prelude
import C00PrimitiveGuard
import Init.Data.List.Lemmas

namespace VegaFaceHalves
open VegaC00Primitive
noncomputable section

/-- A point stores its base-eight coordinate vector and its positive common denominator. -/
abbrev Point := Nat × Nat
abbrev Pair := Point × Point

def coordinate (p : Point) (i : Nat) : Nat := Nat.mod (Nat.div p.1 (Nat.pow 8 i)) 8

/-- Compare the ordered mixed product to 1/25 in the original graph. -/
def bound (p q : Point) : Bool := Nat.ble
  (Nat.mul 25 (energy (coordinate p) (coordinate q))) (Nat.mul p.2 q.2)

def checkPair (e : Pair) : Bool := both (bound e.1 e.2) (bound e.2 e.1)

theorem bounds_of_pair {e : Pair} (h : checkPair e=true) :
    25 * energy (coordinate e.1) (coordinate e.2) ≤ e.1.2 * e.2.2 ∧
    25 * energy (coordinate e.2) (coordinate e.1) ≤ e.2.2 * e.1.2 := by
  have split {a b : Bool} (ok : both a b=true) : a=true ∧ b=true := by
    cases a <;> cases b <;> simp_all [both]
  obtain ⟨f,r⟩ := split h
  exact ⟨Nat.le_of_ble_eq_true f,Nat.le_of_ble_eq_true r⟩

end
end VegaFaceHalves
#print axioms VegaFaceHalves.bounds_of_pair
