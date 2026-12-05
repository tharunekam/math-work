import Init

namespace A087597.DigitLanguage

/-- Bit i in the lower half represents both input digits i and 9-i. -/
def physicalMask (state : Nat) : Nat :=
  (List.range 5).foldl (fun mask i =>
    if state.testBit i then mask ||| (1 <<< (9-i)) else mask) state

/-- Possible final digit pairs after traversing an edge of length d. -/
def transition (state d : Nat) : Nat :=
  let mask := physicalMask state
  ((mask <<< d) ||| (mask >>> d)) &&& 31

def weights : List Nat := [0, 13244682180, 12516306308, 17894429592, 12059688923, 18783621517, 17028902406, 21423564290, 11465522607, 19102670678, 18087797039, 22183693590, 16456179435, 22068786194, 20667188933, 24168724131, 10000000000, 18530118767, 17619396589, 21793550134, 16636291709, 22218692476, 20815699978, 24465767380, 14900348128, 21728302059, 20626679041, 24365722133, 19041970766, 24128663536, 22720969180, 25989019050]

def weight (state : Nat) : Nat := weights[state]?.getD 0

def rowSum (state : Nat) : Nat :=
  ((List.range 10).map (fun d => weight (transition state d))).sum

/-- The empty state has weight zero; all 31 nonempty states have positive weight. -/
theorem state_weights_positive :
    weight 0 = 0 ∧ ((List.range 31).all (fun i => 0 < weight (i+1))) = true := by
  decide

/-- The exact integer supervector certificate for the word growth bound. -/
theorem all_row_bounds :
    ((List.range 32).all (fun s => 1000000 * rowSum s ≤ 8952455 * weight s)) = true := by
  decide

#print axioms A087597.DigitLanguage.all_row_bounds
#print axioms A087597.DigitLanguage.state_weights_positive
end A087597.DigitLanguage
