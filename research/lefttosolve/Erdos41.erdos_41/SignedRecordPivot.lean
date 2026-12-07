module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public section

namespace Erdos41.SignedRecordPivot

/-- At the three distinct negative sites, each proper record has diagonal coefficient −1.
Its other two coefficients belong to {0,1,2}, including the double-positive case. -/
def hasPivot (a b c d e f : Fin 3) : Bool :=
  let a := Int.ofNat a.val
  let b := Int.ofNat b.val
  let c := Int.ofNat c.val
  let d := Int.ofNat d.val
  let e := Int.ofNat e.val
  let f := Int.ofNat f.val
  let x₀ := -1 - c
  let x₁ := a + 1
  let x₂ := b - d
  let y₀ := -1 - e
  let y₁ := a - f
  let y₂ := b + 1
  decide (x₀ * y₁ ≠ y₀ * x₁ ∨ x₀ * y₂ ≠ y₀ * x₂ ∨ x₁ * y₂ ≠ y₁ * x₂)

/-- The two displacement equations admit an invertible minor already on negative sites. -/
theorem negative_site_pivot : ∀ a b c d e f : Fin 3, hasPivot a b c d e f = true := by
  decide +kernel

#print axioms negative_site_pivot

end Erdos41.SignedRecordPivot
