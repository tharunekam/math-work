import W96AffineFieldGraph
import Mathlib.Tactic.LinearCombination

/-! A field lookup certifying the absence of a regular representation of an
integer sum. A square-root table needs verification only on actual squares. -/

namespace W96FieldLookup

open W96AffineFieldGraph

def rootOK (p : ℕ) (roots : ℕ → ℕ) (i : ℕ) : Bool :=
  let d := (i : ZMod p) ^ 2
  let r := roots d.val
  decide (r < p ∧ (r : ZMod p) ^ 2 = d)

/-- A single square test per residue suffices. A table entry outside the field
range is the sentinel for a nonsquare. Unused entries need no certificate. -/
theorem roots_of_blocks {p : ℕ} [NeZero p] (roots : ℕ → ℕ)
    (checked : BlockTrue (rootOK p roots) 0 p) (z : ZMod p) :
    roots (z ^ 2).val < p ∧ (roots (z ^ 2).val : ZMod p) ^ 2 = z ^ 2 := by
  have h := checked z.val (Nat.zero_le _) (ZMod.val_lt z)
  simpa [rootOK, ZMod.natCast_zmod_val] using h

/-- A rejected candidate has either a nonsquare discriminant or two integer
lifts whose encoded sum differs from the requested total plus two. -/
def excludes (p period inv shift : ℕ) (half : ZMod p) (powers roots lift : ℕ → ℕ)
    (t : ℕ) : Bool :=
  let d := code inv (2 * shift) t
  let midpoint := (d : ZMod p) * half
  let product := (powers (d % period) : ZMod p)
  let radius := roots (midpoint ^ 2 - product).val
  let a := lift (midpoint + (radius : ZMod p)).val
  let b := lift (midpoint - (radius : ZMod p)).val
  decide (p ≤ radius ∨ a = 0 ∨ b = 0 ∨ a + b ≠ t + 2)

/-- One lookup rules out every regular pair, including a double. The lookup
table uses the value mark+1 so zero remains available as a missing-entry code. -/
theorem excludes_sound {p period inv shift : ℕ} [Fact p.Prime] (g half : ZMod p)
    (half_spec : (2 : ZMod p) * half = 1) (periodOne : g ^ period = 1)
    (powers roots lift : ℕ → ℕ)
    (power_spec : ∀ d : ℕ, (powers (d % period) : ZMod p) = g ^ (d % period))
    (root_spec : ∀ z : ZMod p,
      roots (z ^ 2).val < p ∧ (roots (z ^ 2).val : ZMod p) ^ 2 = z ^ 2)
    (S : Set ℕ)
    (graph : ∀ x ∈ S, (code inv shift x : ZMod p) = g ^ (code inv shift x % period))
    (lookup : ∀ x ∈ S, lift (code inv shift x : ZMod p).val = x + 1)
    {t : ℕ} (hit : excludes p period inv shift half powers roots lift t = true) :
    ∀ x ∈ S, ∀ y ∈ S, t ≠ x + y := by
  intro x hx y hy equal
  subst t
  let d := code inv (2 * shift) (x + y)
  let A : ZMod p := code inv shift x
  let B : ZMod p := code inv shift y
  let m := (d : ZMod p) * half
  let P : ZMod p := powers (d % period)
  let r := roots (m ^ 2 - P).val
  have dec := pair_decoders g periodOne (graph x hx) (graph y hy)
  have dsum : (d : ZMod p) = A + B := dec.1
  have product : P = A * B := (power_spec d).trans dec.2
  have midsum : m + m = A + B := by
    change (d : ZMod p) * half + (d : ZMod p) * half = A + B
    calc
      _ = (d : ZMod p) * (2 * half) := by ring
      _ = A + B := by rw [half_spec, mul_one, dsum]
  have disc : (A - m) ^ 2 = m ^ 2 - P := by
    rw [product]
    linear_combination -(A * midsum)
  have root := root_spec (A - m)
  rw [disc] at root
  have bound : r < p := root.1
  have square : (r : ZMod p) ^ 2 = m ^ 2 - P := root.2
  have s : (m + (r : ZMod p)) + (m - r) = A + B := by linear_combination midsum
  have v : (m + (r : ZMod p)) * (m - r) = A * B := by
    rw [← product]
    linear_combination -square
  have actual : lift (m + (r : ZMod p)).val ≠ 0 ∧ lift (m - r).val ≠ 0 ∧
      lift (m + (r : ZMod p)).val + lift (m - r).val = x + y + 2 := by
    rcases W96FieldPairs.pair_of_sum_product s v with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, lookup x hx, lookup y hy]
      exact ⟨by omega, by omega, by omega⟩
    · rw [ha, hb, lookup y hy, lookup x hx]
      exact ⟨by omega, by omega, by omega⟩
  have rejected : p ≤ r ∨ lift (m + (r : ZMod p)).val = 0 ∨ lift (m - r).val = 0 ∨
      lift (m + (r : ZMod p)).val + lift (m - r).val ≠ x + y + 2 := of_decide_eq_true hit
  rcases rejected with tooLarge | missingLeft | missingRight | mismatch
  · exact (Nat.not_le_of_lt bound) tooLarge
  · exact actual.1 missingLeft
  · exact actual.2.1 missingRight
  · exact mismatch actual.2.2

end W96FieldLookup
