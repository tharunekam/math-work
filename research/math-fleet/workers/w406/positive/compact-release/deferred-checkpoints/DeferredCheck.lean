import Init

private def node (n cursor : Nat) (cuts : List Nat)
    (ok : n+cursor+cuts.length=3 := by decide +kernel) :
    PLift (n+cursor+cuts.length=3) := ⟨ok⟩

private abbrev packed (code : Nat) := @node code
example : 1+1+([17]:List Nat).length=3 := (packed 1 1 [17]).down
#print packed

