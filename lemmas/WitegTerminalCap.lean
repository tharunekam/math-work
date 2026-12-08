import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Terminal product bound in witeg4's finite abundance search for Erdős 1052.
Each omitted terminal p has cost 2/(p+1). Its cap (p+1)/(p-1) is exactly
the inverse of one minus its cost. -/
namespace WitegTerminalCap

def cost (p : ℕ) : ℚ := 2/((p : ℚ) + 1)
def cap (p : ℕ) : ℚ := ((p : ℚ) + 1)/((p : ℚ) - 1)
def mass : List ℕ → ℚ
  | [] => 0
  | p :: ps => cost p + mass ps
def caps : List ℕ → ℚ
  | [] => 1
  | p :: ps => cap p * caps ps

private theorem cost_nonneg (p : ℕ) : 0 ≤ cost p := by
  unfold cost
  exact div_nonneg (by decide) (add_nonneg (Nat.cast_nonneg p) (by decide))

private theorem cap_pos {p : ℕ} (hp : 1 < p) : 0 < cap p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  unfold cap
  exact div_pos (by linarith) (by linarith)

private theorem cap_ge_one {p : ℕ} (hp : 1 < p) : 1 ≤ cap p := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  unfold cap
  apply (le_div_iff₀ (by linarith)).2
  linarith

private theorem cap_identity {p : ℕ} (hp : 1 < p) : cap p * (1-cost p) = 1 := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  unfold cap cost
  field_simp [show (p : ℚ) + 1 ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  ring

private theorem mass_nonneg (xs : List ℕ) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons p ps ih => exact add_nonneg (cost_nonneg _) ih

private theorem caps_pos {xs : List ℕ} (valid : ∀ p ∈ xs, 1 < p) : 0 < caps xs := by
  induction xs with
  | nil => exact zero_lt_one
  | cons p ps ih =>
    exact mul_pos (cap_pos (valid p (by simp))) (ih fun q hq => valid q (List.mem_cons_of_mem p hq))

private theorem first_order {xs : List ℕ} (valid : ∀ p ∈ xs, 1 < p) :
    caps xs * (1 - mass xs) ≤ 1 := by
  induction xs with
  | nil => simp [caps, mass]
  | cons p ps ih =>
    have vh : 1 < p := valid _ (by simp)
    have vt : ∀ q ∈ ps, 1 < q := fun q hq => valid _ (List.mem_cons_of_mem _ hq)
    have both := mul_nonneg (cost_nonneg p) (mass_nonneg ps)
    have first : 1 - (cost p + mass ps) ≤ (1-cost p)*(1-mass ps) := by nlinarith
    calc
      caps (p :: ps) * (1 - mass (p :: ps))
          ≤ (cap p * caps ps) * ((1-cost p)*(1-mass ps)) :=
            mul_le_mul_of_nonneg_left first (mul_nonneg (cap_pos vh).le (caps_pos vt).le)
      _ = (cap p * (1-cost p)) * (caps ps * (1-mass ps)) := by ring
      _ ≤ 1 := by rw [cap_identity vh, one_mul]; exact ih vt

/-- An upper bound on the omitted mass bounds the entire omitted Euler product. -/
theorem omitted_product {xs : List ℕ} {D : ℚ} (valid : ∀ p ∈ xs, 1 < p)
    (budget : mass xs ≤ D) (small : D < 1) : caps xs ≤ 1/(1-D) := by
  apply (le_div_iff₀ (sub_pos.mpr small)).2
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left budget 1) (caps_pos valid).le).trans
    (first_order valid)

/-- Including extra possible terminals in the finite list can only raise its cap. -/
theorem enumerated_product {xs ys : List ℕ} (sub : xs.Sublist ys)
    (valid : ∀ p ∈ ys, 1 < p) : caps xs ≤ caps ys := by
  induction sub with
  | slnil => exact le_rfl
  | cons p h ih =>
    have vt := fun q hq => valid q (List.mem_cons_of_mem p hq)
    exact (ih vt).trans (le_mul_of_one_le_left (caps_pos vt).le (cap_ge_one (valid _ (by simp))))
  | cons_cons p h ih =>
    exact mul_le_mul_of_nonneg_left (ih fun q hq => valid q (List.mem_cons_of_mem p hq))
      (cap_pos (valid p (by simp))).le

/-- Combine the enumerated terminal factors and the omitted reciprocal budget. -/
theorem terminal_cap {known possible hidden : List ℕ} {D : ℚ}
    (sub : known.Sublist possible) (ve : ∀ p ∈ possible, 1 < p) (vh : ∀ p ∈ hidden, 1 < p)
    (budget : mass hidden ≤ D) (small : D < 1) :
    caps known * caps hidden ≤ caps possible * (1/(1-D)) :=
  mul_le_mul (enumerated_product sub ve) (omitted_product vh budget small) (caps_pos vh).le (caps_pos ve).le

end WitegTerminalCap
