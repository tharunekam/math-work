import ResolutionPages

namespace PentominoResolution

open Erdos142Interval90.Resolution

def mask : List Nat → Nat
  | [] => 0
  | i :: rest => 2^i ||| mask rest

theorem testBit_mask (bits : List Nat) (i : Nat) :
    (mask bits).testBit i = true ↔ i ∈ bits := by
  induction bits with
  | nil => simp [mask]
  | cons x xs ih =>
    by_cases same : x = i
    · subst x
      simp [mask, Nat.testBit_two_pow]
    · have different : i ≠ x := Ne.symm same
      simp [mask, Nat.testBit_two_pow, same, different, ih]

/-- The resolution checker's bit mask agrees with ordinary signed literal
semantics, including repeated variable indices in an input clause. -/
theorem sat_mask (v : Valuation) (pos neg : List Nat) :
    Sat v (mask pos, mask neg) ↔
      (∃ i ∈ pos, v i = true) ∨ (∃ i ∈ neg, v i = false) := by
  simp [Sat, testBit_mask]

theorem coverage_clause (v : Valuation) (choices : List Nat)
    (hit : ∃ i ∈ choices, v i = true) : Sat v (mask choices, 0) :=
  (sat_mask v choices []).mpr (Or.inl hit)

theorem conflict_clause (v : Valuation) (i j : Nat) (separate : ¬ (v i = true ∧ v j = true)) :
    Sat v (0, mask [i,j]) := by
  apply (sat_mask v [] [i,j]).mpr
  right
  cases h : v i with
  | false => exact ⟨i,by simp,h⟩
  | true =>
    have f : v j = false := by cases hj : v j <;> simp_all
    exact ⟨j,by simp,f⟩

/-- The implications and overflow exclusions in the sequential counter
translate to signed bit-mask clauses by the same rule. -/
theorem horn_clause (v : Valuation) (prem conclusion : List Nat)
    (rule : (∀ i ∈ prem, v i = true) → ∃ j ∈ conclusion, v j = true) :
    Sat v (mask conclusion, mask prem) := by
  apply (sat_mask v conclusion prem).mpr
  by_cases h : ∀ i ∈ prem, v i = true
  · exact Or.inl (rule h)
  · right
    apply Classical.byContradiction
    intro none
    apply h
    intro i hi
    cases hv : v i with
    | false => exact False.elim (none ⟨i,hi,hv⟩)
    | true => rfl

end PentominoResolution

#print axioms PentominoResolution.sat_mask
#print axioms PentominoResolution.horn_clause
