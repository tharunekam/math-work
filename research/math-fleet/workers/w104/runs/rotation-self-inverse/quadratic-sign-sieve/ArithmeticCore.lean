import Mathlib

open scoped BigOperators

namespace MathFleet.W104.QuadraticSignSieve

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Counting core; the finite-field realization is a separate obligation. -/
theorem pair_budget {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (h : ∀ b : β, Fintype.card {x : α // f x = b} ≤ 2) :
    Fintype.card α ≤ 2 * Fintype.card β := by
  classical
  let e : α ≃ (Σ b : β, {x : α // f x = b}) :=
    { toFun := fun x => ⟨f x, x, rfl⟩
      invFun := fun y => y.2.1
      left_inv := by intro x; rfl
      right_inv := by
        rintro ⟨b, x, hx⟩
        cases hx
        rfl }
  calc
    Fintype.card α = Fintype.card (Σ b : β, {x : α // f x = b}) :=
      Fintype.card_congr e
    _ = ∑ b : β, Fintype.card {x : α // f x = b} := Fintype.card_sigma
    _ ≤ ∑ _b : β, (2 : ℕ) := Finset.sum_le_sum (fun b _ => h b)
    _ = 2 * Fintype.card β := by simp [Nat.mul_comm]

theorem sign_budget {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (h : ∀ b : β, Fintype.card {x : α // f x = b} ≤ 2)
    (a b c t q : ℕ)
    (hp : 2 * Fintype.card α = a + b + c + t - 2)
    (hi : Fintype.card β = (q - 1) / a) :
    a + b + c + t - 2 ≤ 4 * ((q - 1) / a) := by
  have hh := pair_budget f h
  omega

/-- Closed arithmetic only, for the explicit residual lists in the audit. -/
theorem anchor_134 :
    ([193707721] : List ℕ).all (fun a =>
      ([1, 3, 7327657, 21982971, 6713103182899, 20139309548697, 49191317529892137643, 147573952589676412929] : List ℕ).all (fun c =>
        decide (3 * ((2^67 - 1) / a) < a + c + (2^67 + 1) / c - 2))) = true := by decide

/-- Closed arithmetic only, for the explicit residual lists in the audit. -/
theorem anchor_146 :
    ([1008839999] : List ℕ).all (fun a =>
      ([1, 3, 1753, 5259, 1795918038741070627, 5387754116223211881, 3148244321913096809131, 9444732965739290427393] : List ℕ).all (fun c =>
        decide (3 * ((2^73 - 1) / a) < a + c + (2^73 + 1) / c - 2))) = true := by decide

/-- Closed arithmetic only, for the explicit residual lists in the audit. -/
theorem anchor_158 :
    ([202029703, 542853811961, 1113491139767] : List ℕ).all (fun a =>
      ([1, 3, 201487636602438195784363, 604462909807314587353089] : List ℕ).all (fun c =>
        decide (3 * ((2^79 - 1) / a) < a + c + (2^79 + 1) / c - 2))) = true := by decide

/-- Closed arithmetic only, for the explicit residual lists in the audit. -/
theorem anchor_174 :
    ([9857737155463] : List ℕ).all (fun a =>
      ([1, 9, 59, 531, 3033169, 27298521, 178956971, 1610612739, 96076791871613611, 864691126844522499, 5668530720425203049, 51016776483826827441, 291417146724430384863259, 2622754320519873463769331, 17193611656741392706932281, 154742504910672534362390529] : List ℕ).all (fun c =>
        decide (3 * ((2^87 - 1) / a) < a + c + (2^87 + 1) / c - 2))) = true := by decide

end MathFleet.W104.QuadraticSignSieve

#print axioms MathFleet.W104.QuadraticSignSieve.pair_budget
#print axioms MathFleet.W104.QuadraticSignSieve.sign_budget
#print axioms MathFleet.W104.QuadraticSignSieve.anchor_134
#print axioms MathFleet.W104.QuadraticSignSieve.anchor_146
#print axioms MathFleet.W104.QuadraticSignSieve.anchor_158
#print axioms MathFleet.W104.QuadraticSignSieve.anchor_174
