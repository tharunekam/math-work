import Mathlib

namespace W163.ListFiberRepair

/-- A large average section has a large individual section. No list-size
factor is incurred when retaining an entire translated list. -/
theorem large_section {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (δ : ℝ) (h : δ < ∑ i, w i * f i) :
    ∃ i, δ < f i := by
  classical
  by_contra! hn
  have hb : (∑ i, w i * f i) ≤ ∑ i, w i * δ :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i) (hw i))
  rw [← Finset.sum_mul, hnorm, one_mul] at hb
  exact (not_lt_of_ge hb) h

/-- Fiber labels and an injective within-fiber code embed a restricted
domain in the product of the list and a uniform fiber budget. -/
theorem list_fiber_card {X L C : Type*}
    [Fintype X] [Fintype L] [Fintype C]
    (f : X → L) (c : X → C)
    (hi : ∀ x y, f x = f y → c x = c y → x = y) :
    Fintype.card X ≤ Fintype.card L * Fintype.card C := by
  let g : X → L × C := fun x => (f x, c x)
  have hg : Function.Injective g := by
    intro x y h
    exact hi x y (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective g hg

/-- The aggregate entropy deficit remains after paying the total
logarithmic size of the allowed lists. -/
theorem deficit_arithmetic (m r H e b q : ℕ)
    (hr : H ≤ r + e) (hb : b + e + q ≤ H) (hm : r ≤ m) :
    (m - r) + b + q ≤ m := by
  omega

/-- Independent equal-budget repair steps eventually contradict the
maintained lower bound on reservoir size in exponent coordinates. -/
theorem incompatible_exponents (m loss q : ℕ) (hl : loss < q) (hq : q ≤ m) :
    m - q < m - loss := by
  omega

#print axioms large_section
#print axioms list_fiber_card
#print axioms deficit_arithmetic
#print axioms incompatible_exponents

end W163.ListFiberRepair
