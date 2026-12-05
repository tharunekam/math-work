import W96AffineFieldGraph

/-! Recover a regular ordered pair from its positive integer difference.
This lets the H15 certificate compare two mixed pairs once per exceptional gap. -/

namespace W96FieldDifferences

open W96AffineFieldGraph

theorem difference_decoders {p period inv shift : ℕ} (g : ZMod p) (periodOne : g ^ period = 1)
    (y δ : ℕ)
    (gx : (code inv shift (y + δ) : ZMod p) = g ^ (code inv shift (y + δ) % period))
    (gy : (code inv shift y : ZMod p) = g ^ (code inv shift y % period)) :
    (code inv shift (y + δ) : ZMod p) = (code inv shift y : ZMod p) + (δ * inv : ℕ) ∧
    (code inv shift (y + δ) : ZMod p) =
      (code inv shift y : ZMod p) * g ^ (δ * inv % period) := by
  have add : code inv shift (y + δ) = code inv shift y + δ * inv := by
    unfold code
    ring
  constructor
  · rw [add, Nat.cast_add]
  · calc
      (code inv shift (y + δ) : ZMod p) = g ^ code inv shift (y + δ) :=
        gx.trans (pow_mod_period g periodOne _)
      _ = g ^ code inv shift y * g ^ (δ * inv) := by rw [add, pow_add]
      _ = (code inv shift y : ZMod p) * g ^ (δ * inv % period) :=
        congrArg₂ (· * ·) (gy.trans (pow_mod_period g periodOne _)).symm
          (pow_mod_period g periodOne _).symm

/-- The two keys are the only possible labels of a regular pair at the positive
gap δ. A lift is encoded by its actual mark plus one. -/
def rejectsGap (p period inv : ℕ) [Fact p.Prime] (powers lift : ℕ → ℕ) (δ : ℕ) : Bool :=
  let d := δ * inv
  let ratio : ZMod p := powers (d % period)
  if ratio = 1 then true
  else
    let b := (d : ZMod p) / (ratio - 1)
    let a := b + (d : ZMod p)
    decide (lift a.val = 0 ∨ lift b.val = 0 ∨ lift a.val ≠ lift b.val + δ)

theorem rejectsGap_sound {p period inv shift : ℕ} [Fact p.Prime] (g : ZMod p)
    (periodOne : g ^ period = 1) (powers lift : ℕ → ℕ)
    (power_spec : ∀ d : ℕ, (powers (d % period) : ZMod p) = g ^ (d % period))
    (S : Set ℕ)
    (graph : ∀ x ∈ S, (code inv shift x : ZMod p) = g ^ (code inv shift x % period))
    (lookup : ∀ x ∈ S, lift (code inv shift x : ZMod p).val = x + 1)
    {δ : ℕ} (positive : 0 < δ) (hit : rejectsGap p period inv powers lift δ = true) :
    ∀ y ∈ S, y + δ ∉ S := by
  intro y hy hx
  let d := δ * inv
  let ratio : ZMod p := powers (d % period)
  let A : ZMod p := code inv shift (y + δ)
  let B : ZMod p := code inv shift y
  have dec := difference_decoders g periodOne y δ (graph _ hx) (graph _ hy)
  have plus : A = B + (d : ZMod p) := dec.1
  have mult : A = B * ratio := dec.2.trans (congrArg (B * ·) (power_spec d).symm)
  have lx : lift A.val = y + δ + 1 := lookup _ hx
  have ly : lift B.val = y + 1 := lookup _ hy
  by_cases one : ratio = 1
  · have eq : A = B := by simpa only [one, mul_one] using mult
    have same := congrArg (fun z : ZMod p => lift z.val) eq
    rw [lx, ly] at same
    omega
  · have nonzero : ratio - 1 ≠ 0 := sub_ne_zero.mpr one
    have factor : B * (ratio - 1) = (d : ZMod p) := by
      calc
        _ = B * ratio - B := by ring
        _ = A - B := by rw [mult]
        _ = (d : ZMod p) := by rw [plus]; ring
    have recover : B = (d : ZMod p) / (ratio - 1) := by
      apply mul_right_cancel₀ nonzero
      exact factor.trans (div_mul_cancel₀ _ nonzero).symm
    have actual : lift ((d : ZMod p) / (ratio - 1) + d).val ≠ 0 ∧
        lift ((d : ZMod p) / (ratio - 1)).val ≠ 0 ∧
        lift ((d : ZMod p) / (ratio - 1) + d).val = lift ((d : ZMod p) / (ratio - 1)).val + δ := by
      rw [← recover, ← plus, lx, ly]
      exact ⟨by omega, by omega, by omega⟩
    have fail : lift ((d : ZMod p) / (ratio - 1) + d).val = 0 ∨
        lift ((d : ZMod p) / (ratio - 1)).val = 0 ∨
        lift ((d : ZMod p) / (ratio - 1) + d).val ≠ lift ((d : ZMod p) / (ratio - 1)).val + δ := by
      simpa only [rejectsGap, d, ratio, if_neg one, decide_eq_true_eq] using hit
    rcases fail with h | h | h
    · exact actual.1 h
    · exact actual.2.1 h
    · exact h actual.2.2

end W96FieldDifferences
