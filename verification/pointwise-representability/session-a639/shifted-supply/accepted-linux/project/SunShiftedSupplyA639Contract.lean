import lemmas.SunShiftedSupplyA639

/-!
# Independent shifted-supply and finite-set contracts
-/

namespace SunShiftedSupplyA639Contract

open SunPrimeOrderApplication062e (Counted)
open SunWideColumnsA62e (cap)

private def Clear (r : Nat) : Prop :=
  ∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r

private def Point (n M t J a c r : Nat) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧ Clear r ∧
    ∃ b d : Nat, t + 1 ≤ b ∧ b ≤ (M + 1) * t ∧ d < 9 * J ∧
      n = r + 4 ^ a * 9 ^ b + 4 ^ c * 25 ^ d

/-- Feasible shifts have the full list, independently of the second coefficient. -/
theorem supply {M R α : Nat} (h : Counted M R) (ha : α = 1 ∨ α = 4)
    (n β : Nat) : ∀ s d : Nat, ∃ xs : List Nat, xs.Nodup ∧ R ≤ xs.length ∧
      ∀ x ∈ xs, x < M ∧ (α * 9 ^ (x + s) + β * 25 ^ d ≤ n →
        Clear (n - α * 9 ^ (x + s) - β * 25 ^ d)) :=
  SunShiftedSupplyA639.supply h ha n β

/-- The exact count for the threefold rectangle. -/
theorem triple_set {n M t R : Nat} (h : Counted M R)
    (ht : 1 ≤ t) (hM : 39 ≤ M) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset Nat,
      rs.card = t * ((3 * t) * ((if n % 3 = 1 then 2 else 9) * R)) ∧
      ∀ r ∈ rs, Point n M t (3 * t) a c r :=
  SunShiftedSupplyA639.triple_set h ht hM hc size

/-- The exact count for the wider rectangle, retaining the trimming term. -/
theorem wide_set {n M t R : Nat} (h : Counted M R)
    (ht : 1 ≤ t) (hM : M ≤ cap) (hc : n % 4 ≠ 0)
    (size : 8 * 9 ^ ((M + 1) * t) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : Finset Nat,
      rs.card = (16 * (((M + 1) * t) / 211)) *
        ((if n % 3 = 1 then 2 else 9) * (t * R - (676 - t))) ∧
      ∀ r ∈ rs, Point n M t (16 * (((M + 1) * t) / 211)) a c r :=
  SunShiftedSupplyA639.wide_set h ht hM hc size

end SunShiftedSupplyA639Contract
