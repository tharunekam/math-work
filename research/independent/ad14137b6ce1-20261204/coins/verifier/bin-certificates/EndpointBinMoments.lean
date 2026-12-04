import FiniteBinOccupancy

open Finset
open scoped BigOperators

namespace IndependentCoins489584.Bins

/-- A length-one-block interval takes a suffix from the old binary ball
    and the complementary prefix from the next. Nestedness bounds the count. -/
theorem nested_window_le {α : Type*} [DecidableEq α] (old new cut : Finset α)
    (nested : old ⊆ new ∨ new ⊆ old) :
    ((old \ cut) ∪ (new ∩ cut)).card ≤ max old.card new.card := by
  rcases nested with h|h
  · apply (card_le_card (show (old \ cut) ∪ (new ∩ cut) ⊆ new from ?_)).trans (le_max_right _ _)
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact h (mem_sdiff.mp hx).1
    · exact (mem_inter.mp hx).1
  · apply (card_le_card (show (old \ cut) ∪ (new ∩ cut) ⊆ old from ?_)).trans (le_max_left _ _)
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_sdiff.mp hx).1
    · exact h (mem_inter.mp hx).1

/-- A boundary cylinder and its R sub-bins charge each adjacent endpoint
    at most R times. Works for all natural moments, including the first two. -/
theorem endpoint_power_sum (n R e : ℕ) (a : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hb : ∀ q ∈ range n, ∀ j ∈ range R, b q j ≤ max (a q) (a (q+1))) :
    (∑ q ∈ range n, ∑ j ∈ range R, (b q j)^e) ≤
      (2*R)*(∑ q ∈ range (n+1), (a q)^e) := by
  have each (q : ℕ) (hq : q ∈ range n) (j : ℕ) (hj : j ∈ range R) :
      (b q j)^e ≤ (a q)^e + (a (q+1))^e := by
    rcases le_max_iff.mp (hb q hq j hj) with h|h
    · exact (Nat.pow_le_pow_left h e).trans (by omega)
    · exact (Nat.pow_le_pow_left h e).trans (by omega)
  let S := ∑ q ∈ range (n+1), (a q)^e
  have left : (∑ q ∈ range n, (a q)^e) ≤ S := by
    unfold S
    rw [Finset.sum_range_succ]
    omega
  have right : (∑ q ∈ range n, (a (q+1))^e) ≤ S := by
    unfold S
    rw [Finset.sum_range_succ' (f := fun q => (a q)^e)]
    omega
  calc
    _ ≤ ∑ q ∈ range n, ∑ _j ∈ range R, ((a q)^e+(a (q+1))^e) :=
      sum_le_sum fun q hq => sum_le_sum fun j hj => each q hq j hj
    _ = R*((∑ q ∈ range n, (a q)^e)+(∑ q ∈ range n, (a (q+1))^e)) := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_id, ← sum_add_distrib, mul_sum]
    _ ≤ R*(S+S) := Nat.mul_le_mul_left _ (Nat.add_le_add left right)
    _ = _ := by change R*(S+S)=(2*R)*S; ring

/-- Sufficient no-cover gate in the squared-moment form used by the
    finite-slab integer arithmetic. -/
theorem squared_no_cover {ι : Type*} (bins : Finset ι) (b k : ι → ℕ)
    (K W S₁ S₂ : ℕ) (hK : ∑ i ∈ bins, (k i).choose 2 ≤ K)
    (h₁ : (∑ i ∈ bins, b i) ≤ S₁) (h₂ : (∑ i ∈ bins, (b i)^2) ≤ S₂)
    (hgate : 2*K*S₂ < (W-S₁)^2) : (∑ i ∈ bins, k i*b i) < W := by
  by_contra! h
  have ha : W-S₁ ≤ (∑ i ∈ bins, k i*b i) - ∑ i ∈ bins, b i := by omega
  have z := (Nat.pow_le_pow_left ha 2).trans (occupancy_excess_sq bins b k K hK)
  have zz : (W-S₁)^2 ≤ 2*K*S₂ := z.trans (Nat.mul_le_mul_left _ h₂)
  omega

/-- A strict integer dual limit rules out a fully covered W-site window. -/
theorem price_no_cover {ι : Type*} (bins : Finset ι) (b k : ι → ℕ)
    (d p K W : ℕ) (hp : 0 < p) (hK : ∑ i ∈ bins, (k i).choose 2 ≤ K)
    (hgate : p*K + (∑ i ∈ bins, priceEnvelope (d*b i) p) < d*W) :
    (∑ i ∈ bins, k i*b i) < W := by
  by_contra! h
  have lo := Nat.mul_le_mul_left d h
  have hi := quadratic_price_bound bins b k d p K hp hK
  omega

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.nested_window_le
#print axioms IndependentCoins489584.Bins.endpoint_power_sum
#print axioms IndependentCoins489584.Bins.squared_no_cover
#print axioms IndependentCoins489584.Bins.price_no_cover
