import DegreeThresholds

/-! # Terminal remainders and initial-ordinal degree thresholds -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph
open scoped Cardinal

/-- An initial ordinal of infinite cardinality divides β exactly when
every nonempty terminal summand of β has at least that cardinality. -/
theorem ord_dvd_iff_large_nonempty_tails {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (β : Ordinal.{0}) :
    κ.ord ∣ β ↔ ∀ a t : Ordinal.{0}, a+t = β → 0 < t → κ ≤ t.card := by
  have limit := Cardinal.isSuccLimit_ord infinite
  constructor
  · intro divides a t sum positive
    by_contra! short
    have remSmall : (a % κ.ord).card < κ := Cardinal.lt_ord.mp (Ordinal.mod_lt a limit.ne_zero)
    have small : a % κ.ord + t < κ.ord := by
      apply Cardinal.lt_ord.mpr
      rw [Ordinal.card_add]
      exact Cardinal.add_lt_of_lt infinite remSmall short
    have remainder : β % κ.ord = a % κ.ord + t := by
      calc
        β % κ.ord = (κ.ord * (a / κ.ord) + (a % κ.ord + t)) % κ.ord := by
          rw [← add_assoc, Ordinal.div_add_mod, sum]
        _ = a % κ.ord + t := (Ordinal.mul_add_mod_self _ _ _).trans (Ordinal.mod_eq_of_lt small)
    have pos : 0 < a % κ.ord + t := (show (0 : Ordinal.{0}) ≤ a % κ.ord from bot_le).trans_lt (lt_add_of_pos_right _ positive)
    exact pos.ne' (remainder.symm.trans (Ordinal.mod_eq_zero_of_dvd divides))
  · intro tails
    apply Ordinal.dvd_of_mod_eq_zero
    by_contra ne
    exact (Cardinal.lt_ord.mp (Ordinal.mod_lt β limit.ne_zero)).not_ge
      (tails _ _ (Ordinal.div_add_mod _ _) (pos_iff_ne_zero.mpr ne))

/-- A rayless obstruction on β+1 of maximum degree at most μ exists
exactly when β ends with a nonempty block of cardinality at most μ. -/
theorem bounded_degree_successor_counterexample_iff_short_tail {μ : Cardinal.{0}} (infinite : ℵ₀ ≤ μ)
    (β : Ordinal.{0}) :
    (∃ G : SimpleGraph (Order.succ β).ToType, (∀ x, #(G.neighborSet x) ≤ μ) ∧
      ¬ HasRay G ∧ Order.succ β ∉ independentSpectrum G) ↔
      ∃ a t : Ordinal.{0}, a+t = β ∧ 0 < t ∧ t.card ≤ μ := by
  have positive := (bounded_degree_successor_iff_dvd infinite β).trans
    (ord_dvd_iff_large_nonempty_tails (infinite.trans (Order.le_succ μ)) β)
  simp only [Order.succ_le_iff] at positive
  have neg := positive.not
  push Not at neg
  exact neg

end OrdinalRay

#print axioms OrdinalRay.ord_dvd_iff_large_nonempty_tails
#print axioms OrdinalRay.bounded_degree_successor_counterexample_iff_short_tail
