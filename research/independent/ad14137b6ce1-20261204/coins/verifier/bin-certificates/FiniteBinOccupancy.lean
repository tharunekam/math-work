import Mathlib

open scoped BigOperators
open Finset

namespace IndependentCoins489584.Bins

/-- Surplus coverage bought by k centers after pricing their unordered pairs. -/
def priceScore (a p k : ℕ) : ℤ :=
  (k : ℤ) * a - (p : ℤ) * k.choose 2

lemma priceScore_succ (a p k : ℕ) :
    priceScore a p (k+1) = priceScore a p k + a - (p : ℤ) * k := by
  unfold priceScore
  rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
  push_cast
  ring

/-- The discrete quadratic score peaks at the integer ceiling of a/p. -/
theorem priceScore_le_peak (a p k : ℕ) (hp : 0<p) :
    priceScore a p k ≤ priceScore a p (a ⌈/⌉ p) := by
  let t := a ⌈/⌉ p
  have inc (i : ℕ) (hi : i<t) : priceScore a p i ≤ priceScore a p (i+1) := by
    have h : p*i<a := lt_of_not_ge (fun h => hi.not_ge ((ceilDiv_le_iff_le_mul hp).2 h))
    rw [priceScore_succ]
    have hc : (p:ℤ)*i<(a:ℤ) := by exact_mod_cast h
    omega
  have dec (i : ℕ) (hi : t ≤ i) : priceScore a p (i+1) ≤ priceScore a p i := by
    have h : a ≤ p*i := (ceilDiv_le_iff_le_mul hp).1 hi
    have hc : (a:ℤ) ≤ (p:ℤ)*i := by exact_mod_cast h
    rw [priceScore_succ]
    omega
  change priceScore a p k ≤ priceScore a p t
  rcases le_total k t with hk|hk
  · have aux (j : ℕ) (hj : k ≤ j) : j ≤ t → priceScore a p k ≤ priceScore a p j := by
      induction j,hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih =>
        intro ht
        exact (ih (by omega)).trans (inc i (by omega))
    exact aux t hk le_rfl
  · induction k,hk using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (dec i hi).trans ih

/-- An integer version of the maximizing score, for natural-number certificates. -/
def priceEnvelope (a p : ℕ) : ℕ := (priceScore a p (a ⌈/⌉ p)).toNat

lemma priced_bin (a p k : ℕ) (hp : 0<p) :
    k*a ≤ priceEnvelope a p + p*k.choose 2 := by
  have h := priceScore_le_peak a p k hp
  have z : (k:ℤ)*a ≤ (priceEnvelope a p : ℤ) + (p:ℤ)*k.choose 2 := by
    unfold priceEnvelope
    change (k:ℤ)*a - (p:ℤ)*k.choose 2 ≤ _ at h
    omega
  exact_mod_cast z

/-- Aggregate integer dual against a global upper bound K on pairs of centers. -/
theorem quadratic_price_bound {ι : Type*} (s : Finset ι) (b k : ι → ℕ)
    (d p K : ℕ) (hp : 0<p) (hK : ∑ i ∈ s, (k i).choose 2 ≤ K) :
    d*(∑ i ∈ s, k i*b i) ≤ p*K + ∑ i ∈ s, priceEnvelope (d*b i) p := by
  calc
    _ = ∑ i ∈ s, k i*(d*b i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ i ∈ s, (priceEnvelope (d*b i) p + p*(k i).choose 2) :=
      Finset.sum_le_sum fun i _ => priced_bin (d*b i) p (k i) hp
    _ = (∑ i ∈ s, priceEnvelope (d*b i) p) + p*(∑ i ∈ s, (k i).choose 2) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by have h := Nat.mul_le_mul_left p hK; omega

lemma pred_sq_le_twice_choose (k : ℕ) : (k-1)^2 ≤ 2*k.choose 2 := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_sub_one]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ (n+1) 1, Nat.choose_one_right]
      nlinarith

/-- Squared Cauchy--Schwarz coverage bound. All quantities, including the
    truncated excess, are natural numbers. -/
theorem occupancy_excess_sq {ι : Type*} (s : Finset ι) (b k : ι → ℕ) (K : ℕ)
    (hK : ∑ i ∈ s, (k i).choose 2 ≤ K) :
    ((∑ i ∈ s, k i*b i) - ∑ i ∈ s, b i)^2 ≤
      (2*K)*(∑ i ∈ s, (b i)^2) := by
  let z : ι → ℕ := fun i => k i - 1
  have hk : ∑ i ∈ s, k i*b i ≤ (∑ i ∈ s, b i) + ∑ i ∈ s, z i*b i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp [z]
    cases k i <;> simp [Nat.succ_mul, Nat.add_comm]
  have hz : ∑ i ∈ s, z i ^ 2 ≤ 2*K := by
    calc
      _ ≤ ∑ i ∈ s, 2*(k i).choose 2 := Finset.sum_le_sum fun i _ => pred_sq_le_twice_choose (k i)
      _ = 2*(∑ i ∈ s, (k i).choose 2) := (Finset.mul_sum ..).symm
      _ ≤ 2*K := Nat.mul_le_mul_left 2 hK
  calc
    _ ≤ (∑ i ∈ s, z i*b i)^2 := by gcongr; omega
    _ ≤ (∑ i ∈ s, z i^2)*(∑ i ∈ s, (b i)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s z b
    _ ≤ _ := Nat.mul_le_mul_right _ hz

end IndependentCoins489584.Bins

#print axioms IndependentCoins489584.Bins.priceScore_le_peak
#print axioms IndependentCoins489584.Bins.quadratic_price_bound
#print axioms IndependentCoins489584.Bins.occupancy_excess_sq
