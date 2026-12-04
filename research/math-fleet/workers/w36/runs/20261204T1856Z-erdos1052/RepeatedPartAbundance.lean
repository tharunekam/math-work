import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open scoped BigOperators

namespace MathFleet.W36.Abundance

/-- One step of an elementary telescoping majorant for the odd-square factors. -/
theorem odd_square_step (x : ℚ) (hx : 0 < x) :
    (4 * x / (3 * x + 1)) * (1 + 1 / (2 * x + 1) ^ 2) ≤
      4 * (x + 1) / (3 * x + 4) := by
  have hd : 0 < (2 * x + 1) ^ 2 := by positivity
  have hleft : 0 < (3 * x + 1) * (2 * x + 1) ^ 2 := by positivity
  have hright : 0 < 3 * x + 4 := by positivity
  rw [one_add_div (ne_of_gt hd), div_mul_div_comm]
  apply (div_le_div_iff₀ hleft hright).2
  nlinarith [sq_nonneg x]

/-- The first `r` odd bases 3, 5, ..., 2r+1 have a rational majorant below 4/3. -/
theorem odd_square_prefix_bound (r : ℕ) :
    (∏ i ∈ Finset.range r, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) ≤
      4 * ((r : ℚ) + 1) / (3 * (r : ℚ) + 4) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [Finset.prod_range_succ]
      calc
        _ ≤ (4 * ((r : ℚ) + 1) / (3 * (r : ℚ) + 4)) *
            (1 + 1 / (2 * (r : ℚ) + 3) ^ 2) :=
          mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ 4 * ((r.succ : ℚ) + 1) / (3 * (r.succ : ℚ) + 4) := by
          convert odd_square_step ((r : ℚ) + 1) (by positivity) using 1 <;>
            push_cast <;> ring

/-- The majorant stays strictly below 4/3 for every finite prefix. -/
theorem odd_square_prefix_lt (r : ℕ) :
    (∏ i ∈ Finset.range r, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) < 4 / 3 := by
  apply lt_of_le_of_lt (odd_square_prefix_bound r)
  apply (div_lt_div_iff₀ (by positivity : (0 : ℚ) < 3 * r + 4)
    (by norm_num : (0 : ℚ) < 3)).2
  nlinarith

/-- Any finite subproduct of the odd-square factors is below the same bound. -/
theorem odd_square_subproduct_lt (s : Finset ℕ) :
    (∏ i ∈ s, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) < 4 / 3 := by
  have hs : s ⊆ Finset.range (s.sup id + 1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  apply lt_of_le_of_lt
    (Finset.prod_le_prod_of_subset_of_one_le hs (fun _ _ => by positivity) ?_)
    (odd_square_prefix_lt (s.sup id + 1))
  intro i _ _
  exact le_add_of_nonneg_right (by positivity)

/-- A finite set of distinct odd natural bases at least three has square-abundance below 4/3. -/
theorem odd_base_square_product_lt (s : Finset ℕ)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p) :
    (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ 2)) < 4 / 3 := by
  let g : ℕ → ℕ := fun p => (p - 3) / 2
  have hrepr (p : ℕ) (hp : p ∈ s) : 2 * g p + 3 = p := by
    have hp3 := hthree p hp
    obtain ⟨k, hk⟩ := hodd p hp
    dsimp [g]
    omega
  have hinj : Set.InjOn g s := by
    intro p hp q hq hpq
    have hp' := hrepr p hp
    have hq' := hrepr q hq
    omega
  have heq : (∏ i ∈ s.image g, (1 + 1 / (2 * (i : ℚ) + 3) ^ 2)) =
      ∏ p ∈ s, (1 + 1 / (p : ℚ) ^ 2) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro p hp
    have hq : (2 : ℚ) * (g p : ℚ) + 3 = p := by exact_mod_cast hrepr p hp
    rw [hq]
  rw [← heq]
  exact odd_square_subproduct_lt (s.image g)

/-- Repeated odd prime-power components contribute strictly less than 4/3 in total.
The proof only needs distinct odd bases at least three; primality is not required. -/
theorem repeated_part_abundance_lt_four_thirds (s : Finset ℕ) (e : ℕ → ℕ)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 2 ≤ e p) :
    (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) < 4 / 3 := by
  apply lt_of_le_of_lt ?_ (odd_base_square_product_lt s hodd hthree)
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro p hp
  have hp0 : (0 : ℚ) < p := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) (hthree p hp))
  have hp1 : (1 : ℚ) ≤ p := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 3) (hthree p hp))
  exact add_le_add (le_refl 1)
    (one_div_le_one_div_of_le (pow_pos hp0 2) (pow_le_pow_right₀ hp1 (hexp p hp)))

/-- Including a positive binary component still leaves the total abundance below two
if every odd component is repeated. This is a statement about the displayed product. -/
theorem binary_times_repeated_abundance_lt_two (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ)
    (ha : 0 < a) (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 2 ≤ e p) :
    (1 + 1 / (2 : ℚ) ^ a) * (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) < 2 := by
  have habound : (2 : ℚ) ≤ 2 ^ a := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
  have hb : (1 : ℚ) + 1 / 2 ^ a ≤ 3 / 2 := by
    have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) habound
    linarith
  calc
    _ < (1 + 1 / (2 : ℚ) ^ a) * (4 / 3) :=
      mul_lt_mul_of_pos_left (repeated_part_abundance_lt_four_thirds s e hodd hthree hexp)
        (by positivity)
    _ ≤ (3 / 2 : ℚ) * (4 / 3) := mul_le_mul_of_nonneg_right hb (by norm_num)
    _ = 2 := by norm_num

/-- A complete rational unitary-perfect balance requires an odd component of exponent one.
The connection from the upstream divisor definition to this balance is separate. -/
theorem exists_simple_component_of_rational_balance
    (s : Finset ℕ) (e : ℕ → ℕ) (a : ℕ) (ha : 0 < a)
    (hodd : ∀ p ∈ s, Odd p) (hthree : ∀ p ∈ s, 3 ≤ p)
    (hexp : ∀ p ∈ s, 1 ≤ e p)
    (hbalance : (1 + 1 / (2 : ℚ) ^ a) *
      (∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)) = 2) :
    ∃ p ∈ s, e p = 1 := by
  by_contra h
  push Not at h
  have he2 : ∀ p ∈ s, 2 ≤ e p := by
    intro p hp
    have := hexp p hp
    have := h p hp
    omega
  have hlt := binary_times_repeated_abundance_lt_two s e a ha hodd hthree he2
  rw [hbalance] at hlt
  exact (lt_irrefl 2) hlt

end MathFleet.W36.Abundance

#print axioms MathFleet.W36.Abundance.odd_square_step
#print axioms MathFleet.W36.Abundance.odd_square_prefix_bound
#print axioms MathFleet.W36.Abundance.odd_square_prefix_lt
#print axioms MathFleet.W36.Abundance.odd_square_subproduct_lt
#print axioms MathFleet.W36.Abundance.odd_base_square_product_lt
#print axioms MathFleet.W36.Abundance.repeated_part_abundance_lt_four_thirds
#print axioms MathFleet.W36.Abundance.binary_times_repeated_abundance_lt_two
#print axioms MathFleet.W36.Abundance.exists_simple_component_of_rational_balance
