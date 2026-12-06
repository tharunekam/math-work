import Mathlib

/-! Hereditary old-row feasibility and the sharpened numerical cap budget.
The native geometry and finite classification are premises, not axioms. -/
namespace FleetHelpers.FiveCoverPGSevenDefect

theorem subdefect_covered {α β : Type*} [DecidableEq α]
    (core small large extras : Finset α) (rows : Finset β)
    (hits : α → β → Prop) (hsub : small ⊆ large)
    (h : ∀ q ∈ rows, (∀ t ∈ core, hits t q → t ∈ large) →
      ∃ t ∈ extras, hits t q) :
    ∀ q ∈ rows, (∀ t ∈ core, hits t q → t ∈ small) →
      ∃ t ∈ extras, hits t q := by
  intro q hq hs
  exact h q hq (fun t ht hh => hsub (hs t ht hh))

/-- The same extra family covers the rows for every six-subset of a
seven-defect pattern, and hence each subset must pass any sound
six-defect old-row filter. -/
theorem subdefect_filter {α β : Type*} [DecidableEq α]
    (core missing extras : Finset α) (rows : Finset β)
    (hits : α → β → Prop) (allowed : Finset α → Prop)
    (hbudget : extras.card ≤ 12)
    (hcover : ∀ q ∈ rows, (∀ t ∈ core, hits t q → t ∈ missing) →
      ∃ t ∈ extras, hits t q)
    (hfilter : ∀ s : Finset α, s.card = 6 →
      (∃ e : Finset α, e.card ≤ 12 ∧
        ∀ q ∈ rows, (∀ t ∈ core, hits t q → t ∈ s) →
          ∃ t ∈ e, hits t q) → allowed s) :
    ∀ s ⊆ missing, s.card = 6 → allowed s := by
  intro s hs hcard
  exact hfilter s hcard
    ⟨extras, hbudget, subdefect_covered core s missing extras rows hits hs hcover⟩

/-- At seven defects the improved cap-union upper bound for eleven
pairs forces at most twelve old extra triples. -/
theorem seven_budget (e p total : ℕ)
    (hcount : total + 7 = 52 + e + p)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * e + 18 * p)
    (hten : p ≤ 10 → 234 ≤ 169 + 4 * e)
    (heleven : p ≤ 11 → 234 ≤ 180 + 4 * e) : e ≤ 12 := by
  by_contra hn
  have hmax : e ≤ 14 := by omega
  have hp : p ≤ 11 := by omega
  have hh := heleven hp
  have he : 14 ≤ e := by omega
  have hp' : p ≤ 10 := by omega
  have hh' := hten hp'
  omega

end FleetHelpers.FiveCoverPGSevenDefect
