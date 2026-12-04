import Green14Endpoint

open Green14Search

/-- With no hints at all, a red triple closes on the first propagation sweep. -/
example : visit (σ := Nat) (fun _ _ _ => none) 1 1 37
    (point 0 ||| point 1 ||| point 2) 0 = some 37 := by decide +kernel

/-- Empty depth cannot certify even a contradictory board. -/
example : visit (σ := Nat) (fun _ _ _ => none) 1 0 37
    (point 0 ||| point 1 ||| point 2) 0 = none := rfl

#print axioms Green14Search.visit_sound
#print axioms Green14Search.fromClosedSearch
