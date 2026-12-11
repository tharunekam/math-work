import lemmas.SunSpacedProduct08fc

/-!
# Independent arithmetic contracts for the exclusive-prime product bound
-/

namespace SunSpacedProduct08fcContract

open SunSpacedProduct08fc (progressionProduct)

theorem progression_pos {start : Nat} (step count : Nat) (hs : 0 < start) :
    0 < progressionProduct start step count :=
  SunSpacedProduct08fc.progression_pos step count hs

theorem progression_mono_count {start step m n : Nat} (hs : 0 < start)
    (hmn : m ≤ n) : progressionProduct start step m ≤ progressionProduct start step n :=
  SunSpacedProduct08fc.progression_mono_count hs hmn

theorem progression_le_prod (xs : List Nat) {start step : Nat}
    (lower : ∀ x ∈ xs, start ≤ x)
    (spaced : xs.Pairwise (fun x y => x + step ≤ y)) :
    progressionProduct start step xs.length ≤ xs.prod :=
  SunSpacedProduct08fc.progression_le_prod xs lower spaced

theorem gap_four {x y : Nat} (lt : x < y) (same : x % 4 = y % 4) : x + 4 ≤ y :=
  SunSpacedProduct08fc.gap_four lt same

theorem inert_progression_le_prod (xs : List Nat)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) :
    progressionProduct 9283 4 xs.length ≤ xs.prod :=
  SunSpacedProduct08fc.inert_progression_le_prod xs lower inert ordered

theorem multiplier_lower_bound (xs : List Nat) {h k : Nat}
    (hh : 0 < h) (count : k ≤ xs.length)
    (lower : ∀ x ∈ xs, 9283 ≤ x)
    (inert : ∀ x ∈ xs, x % 4 = 3)
    (ordered : xs.Pairwise (fun x y => x < y)) (divides : xs.prod ∣ h) :
    progressionProduct 9283 4 k ≤ h :=
  SunSpacedProduct08fc.multiplier_lower_bound xs hh count lower inert ordered divides

end SunSpacedProduct08fcContract
