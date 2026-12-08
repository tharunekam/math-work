import PageWindow

namespace PageWindow

/-- An abstract decoder lookup. Every leaf is below 128; larger entries are internal nodes. -/
def symbol (branch : Nat → Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, offset, _ => (0, offset)
  | fuel+1, offset, node =>
    let entry := branch node offset
    if entry < 128 then (entry, offset+1) else symbol branch fuel (offset+1) (entry-128)

theorem symbol_width (branch : Nat → Nat → Nat) (fuel offset node : Nat) :
    (symbol branch fuel offset node).1 < 128 := by
  induction fuel generalizing offset node with
  | zero => change 0 < 128; decide
  | succ fuel ih =>
    by_cases leaf : branch node offset < 128
    · simp [symbol, leaf]
    · simpa [symbol, leaf] using ih (offset+1) (branch node offset-128)

theorem natural_field (page : Nat → Nat) (bounded : ∀ i, page i < 2^4096)
    (branch : Nat → Nat → Nat) (offset : Nat) :
    (let (width, next) := symbol branch 32 offset 0
     let (value, last) := takeBits (streamBit page) width next 1
     (value-1, last)) =
    (let (width, next) := symbol branch 32 offset 0
     (2^width + window page next width - 1, next+width)) := by
  cases record : symbol branch 32 offset 0 with
  | mk width next =>
    have bound := symbol_width branch 32 offset 0
    rw [record] at bound
    have short : width ≤ 4096 := by
      change width < 128 at bound
      omega
    simp [takeBits_window page bounded next width 1 short]

end PageWindow

#print axioms PageWindow.natural_field
