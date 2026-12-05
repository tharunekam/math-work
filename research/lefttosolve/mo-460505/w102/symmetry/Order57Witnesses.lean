prelude
import Init.Data.Nat.Div.Basic
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Omega

/-! Numerical obstruction and six residual mixed-line configurations for
the group of order 57. Full orbit enumeration appears in check_order57.py. -/

namespace MO460505.Order57

/-- A 7-set in an STS(13) contains at most five complete triples. -/
theorem seven_set_count (n0 n1 n2 n3 : Nat)
    (pair_count : n2 + 3*n3 = 21)
    (incidence_count : n1 + 2*n2 + 3*n3 = 42)
    (line_count : n0 + n1 + n2 + n3 = 26) : n3 ≤ 5 := by omega

def spin (x : Nat) : Nat :=
  let layer := x/19
  let nextLayer := if layer == 0 then 0 else 1 + 3*((layer-1)/3) + layer%3
  nextLayer*19 + (7*x)%19

def move (x d : Nat) : Nat := 19*(x/19) + (x+d)%19

/-- Generate the orbit of the line through 0, a, and its outside point b. -/
noncomputable def mixedLines (a b : Nat) : List (Nat × Nat × Nat) :=
  [(a,b), (spin a, spin b), (spin (spin a), spin (spin b))].flatMap fun r =>
    (List.range 19).map fun d => (d, move r.1 d, move r.2 d)

structure Record where
  anchors : Nat × Nat × Nat
  cyclePoint : Nat
  outside : List Nat

def records : List Record :=
  [⟨(76,19,63),4,[23,47,63]⟩, ⟨(76,19,71),10,[32,53,67]⟩,
   ⟨(19,76,29),8,[37,50,65]⟩, ⟨(19,76,31),1,[19,38,57]⟩,
   ⟨(19,60,76),2,[21,52,60]⟩, ⟨(19,64,76),5,[35,55,62]⟩]

noncomputable def check (r : Record) : Bool :=
  let (a,b,c) := r.anchors
  let x := r.cyclePoint
  let inside := [0, x, spin x, spin (spin x)]
  let seven := inside ++ r.outside
  let lines := mixedLines 1 a ++ mixedLines 2 b ++ mixedLines 4 c
  let hits := lines.filter fun line =>
    inside.contains line.1 && inside.contains line.2.1 && r.outside.contains line.2.2
  seven.eraseDups.length == 7 && hits.eraseDups.length == 6

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem six_witnesses : records.all check = true := by decide

#print axioms seven_set_count
#print axioms six_witnesses

end MO460505.Order57
