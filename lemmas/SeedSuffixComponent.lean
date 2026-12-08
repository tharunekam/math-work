import SeedSuffixBudget
import SeedProductResidue
import SeedProgressionBound
import ResidualFull

/-!
# Outside valuation required by the level-18 seed component

A marked zero-valuation row and the residual lower bound on every row feed
the suffix recurrence. The larger bounds assume a stronger lower bound on the
marked row. Even valuations increase the triple-sector deficit by one.
-/

namespace SeedSuffixComponent

private theorem even_sum (rows : List (Nat × Nat))
    (even : ∀ v ∈ rows, v.2 % 2 = 0) : (rows.map Prod.snd).sum % 2 = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have head := even row (List.mem_cons_self ..)
    have tail := ih (fun v hv => even v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons, List.sum_cons]
    omega

section

variable {rows : List (Nat × Nat)} {m : Nat}
variable (positive : 0 < m)
variable (seed : ∀ v ∈ rows, 1 < v.1 ∧ v.1 ∣ 53^786432+1 ∧ v.1 % 524288 = 1)
variable (form : ∀ v ∈ rows, ∃ c : Nat, v.1+1 = 2*c*53^v.2)
variable (factorization : 53^m+1 = 2*(rows.map Prod.fst).prod)

include positive seed form factorization

private theorem recurrence {P : Nat} (lower : ∀ p, (p,0) ∈ rows → P ≤ p) :
    ∃ t, m ≤ SeedSuffixRecurrence.run t (m - (rows.map Prod.snd).sum) ∧
      2*P*2057^t ≤ 53^(m - (rows.map Prod.snd).sum)+1 ∧ (rows.map Prod.snd).sum ≤ m := by
  obtain ⟨p, marked, _, _⟩ := SeedProductResidue.zero_row positive factorization form
  have residuals : DonorBudget.LargeResiduals rows := by
    intro v hv
    obtain ⟨c, h⟩ := form v hv
    obtain ⟨large, divisor, residue⟩ := seed v hv
    have size := ResidualFull.exceeds1025 large divisor residue h
    have congr := ResidualCofactor.mod_four residue h
    exact ⟨c, by omega, h⟩
  exact SeedSuffixBudget.from_rows factorization residuals marked (lower p marked)

/-- The seed rows leave at least 36 valuation units for the pure exponent and
39 for the triple exponent. -/
theorem component :
    (m = 262144 → (rows.map Prod.snd).sum + 36 ≤ m) ∧
    (m = 786432 → (rows.map Prod.snd).sum + 39 ≤ m) := by
  have lower (p : Nat) (marked : (p,0) ∈ rows) : 34359738370 ≤ p := by
    obtain ⟨large, divisor, residue⟩ := seed (p,0) marked
    exact SeedProgressionBound.divisor_lower_bound large residue divisor
  obtain ⟨t, run, budget, sum_le⟩ := recurrence positive seed form factorization lower
  constructor
  · intro pure
    have gap := (SeedSuffixRecurrence.bounds (Or.inl pure) run budget).1 pure
    omega
  · intro triple
    have gap := (SeedSuffixRecurrence.bounds (Or.inr triple) run budget).2 triple
    omega

/-- A stronger progression bound on zero-valuation rows improves the two
component deficits to 38 and 41. -/
theorem component_large (lower : ∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) :
    (m = 262144 → (rows.map Prod.snd).sum + 38 ≤ m) ∧
    (m = 786432 → (rows.map Prod.snd).sum + 41 ≤ m) := by
  obtain ⟨t, run, budget, sum_le⟩ := recurrence positive seed form factorization lower
  constructor
  · intro pure
    have gap := (SeedSuffixRecurrence.bounds_large (Or.inl pure) run budget).1 pure
    omega
  · intro triple
    have gap := (SeedSuffixRecurrence.bounds_large (Or.inr triple) run budget).2 triple
    omega

/-- In the full valuation balance, outside donors must supply the component
deficit in addition to the difference between the total and component exponents. -/
theorem outside {e out : Nat} (included : m ≤ e)
    (balance : out + (rows.map Prod.snd).sum = e) :
    (m = 262144 → e-m+36 ≤ out) ∧ (m = 786432 → e-m+39 ≤ out) := by
  obtain ⟨pure, triple⟩ := component positive seed form factorization
  exact ⟨fun hm => by have := pure hm; omega, fun hm => by have := triple hm; omega⟩

theorem outside_large {e out : Nat} (lower : ∀ p, (p,0) ∈ rows → 786432000000002 ≤ p)
    (included : m ≤ e) (balance : out + (rows.map Prod.snd).sum = e) :
    (m = 262144 → e-m+38 ≤ out) ∧ (m = 786432 → e-m+41 ≤ out) := by
  obtain ⟨pure, triple⟩ := component_large positive seed form factorization lower
  exact ⟨fun hm => by have := pure hm; omega, fun hm => by have := triple hm; omega⟩

/-- When every seed valuation is even, the triple-sector deficit is at least
40. With the stronger progression premise it is at least 42. -/
theorem outside_triple_even {e out : Nat} (triple : m = 786432)
    (even : ∀ v ∈ rows, v.2 % 2 = 0)
    (included : m ≤ e) (balance : out + (rows.map Prod.snd).sum = e) :
    e-m+40 ≤ out ∧ ((∀ p, (p,0) ∈ rows → 786432000000002 ≤ p) → e-m+42 ≤ out) := by
  have parity := even_sum rows even
  constructor
  · have bound := (component positive seed form factorization).2 triple
    omega
  · intro lower
    have bound := (component_large positive seed form factorization lower).2 triple
    omega

end
end SeedSuffixComponent
