import CorridorBinArithmetic

open Finset
open scoped BigOperators

namespace IndependentCoins489584.WeightedBinary

open IndependentCoins489584.Bins

theorem sum_even_odd (f : ℕ → ℚ) (n : ℕ) :
    (∑ x∈range (2*n), f x) = ∑ j∈range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega]
    simp only [sum_range_succ,ih]
    ring

/-- Exact weighted mass of any whole number of high binary blocks. -/
theorem weighted_block_sum (s B : ℕ) (t : ℚ) :
    (∑ x∈range (B*2^s), t^(residualCost s x)) =
      (∑ b∈range B, t^b)*(1+t)^s := by
  induction s with
  | zero => simp [residualCost]
  | succ s ih =>
    rw [pow_succ (2:ℕ) s,show B*(2^s*2)=2*(B*2^s) by ring,sum_even_odd]
    calc
      _ = (1+t)*(∑ j∈range (B*2^s), t^(residualCost s j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [residualCost_even,residualCost_odd,pow_succ]
        ring
      _ = _ := by rw [ih,pow_succ]; ring

theorem weighted_prefix_sum_le (s n : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t<1) :
    (∑ x∈range n, t^(residualCost s x))≤(1+t)^s/(1-t) := by
  have hpow : 1≤(2:ℕ)^s := by positivity
  have hsize : n≤n*2^s := by nlinarith
  calc
    _ ≤ ∑ x∈range (n*2^s), t^(residualCost s x) :=
      sum_le_sum_of_subset_of_nonneg (range_mono hsize) (fun _ _ _ => pow_nonneg ht _)
    _ = (∑ b∈range n, t^b)*(1+t)^s := weighted_block_sum s n t
    _ ≤ (1/(1-t))*(1+t)^s :=
      mul_le_mul_of_nonneg_right (finite_geom_le t n ht ht1) (by positivity)
    _ = _ := by ring

theorem residualCost_whole_block (s B : ℕ) : residualCost s (2^s*B)=B := by
  induction s with
  | zero => simp [residualCost]
  | succ s ih =>
    rw [pow_succ',show 2*2^s*B=2*(2^s*B) by ring,residualCost_even,ih]

theorem downward_even (s j : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    max 0 (t^(residualCost (s+1) (2*j))-t^(residualCost (s+1) (2*j+1))) =
      (1-t)*t^(residualCost s j) := by
  rw [residualCost_even,residualCost_odd,pow_succ]
  have hpow := pow_nonneg ht (residualCost s j)
  have hdiff : 0≤t^(residualCost s j)-t^(residualCost s j)*t := by
    nlinarith
  rw [max_eq_right hdiff]
  ring

theorem downward_odd (s j : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    max 0 (t^(residualCost (s+1) (2*j+1))-t^(residualCost (s+1) (2*j+1+1)))=0 := by
  have hcost : residualCost s (j+1)≤residualCost s j+1 := by
    simpa using residualCost_add_pow s 0 j (Nat.zero_le s)
  have hpower := pow_le_pow_of_le_one ht ht1 hcost
  rw [show 2*j+1+1=2*(j+1) by omega,residualCost_even,residualCost_odd]
  exact max_eq_left (sub_nonpos.mpr hpower)

theorem downward_block_sum (s B : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    (∑ x∈range (B*2^(s+1)),
      max 0 (t^(residualCost (s+1) x)-t^(residualCost (s+1) (x+1)))) =
      (1-t)*(∑ b∈range B, t^b)*(1+t)^s := by
  rw [pow_succ (2:ℕ) s,show B*(2^s*2)=2*(B*2^s) by ring,sum_even_odd]
  calc
    _ = ∑ j∈range (B*2^s), (1-t)*t^(residualCost s j) := by
      apply sum_congr rfl
      intro j _
      rw [downward_even s j t ht ht1,downward_odd s j t ht ht1,add_zero]
    _ = (1-t)*(∑ j∈range (B*2^s), t^(residualCost s j)) := (mul_sum ..).symm
    _ = _ := by rw [weighted_block_sum]; ring

theorem upward_downward_balance (f : ℕ → ℚ) (n : ℕ) :
    (∑ x∈range n, max 0 (f (x+1)-f x))+f 0 =
      (∑ x∈range n, max 0 (f x-f (x+1)))+f n := by
  have each (a b : ℚ) : max 0 (b-a)-max 0 (a-b)=b-a := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right (by linarith : 0≤b-a),max_eq_left (by linarith : a-b≤0)]
      ring
    · rw [max_eq_left (by linarith : b-a≤0),max_eq_right (by linarith : 0≤a-b)]
      ring
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ]
    linarith [each (f n) (f (n+1))]

/-- The boundary from coefficient zero to the first coefficient is included.
    The exact downward mass and endpoint remainder avoid infinite sums. -/
theorem upward_whole_blocks_le (s B : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    1+(∑ x∈range (B*2^(s+1)),
      max 0 (t^(residualCost (s+1) (x+1))-t^(residualCost (s+1) x)))≤(1+t)^s := by
  have balance := upward_downward_balance (fun x => t^(residualCost (s+1) x)) (B*2^(s+1))
  rw [downward_block_sum s B t ht ht1,residualCost_zero,pow_zero,
    show B*2^(s+1)=2^(s+1)*B by ring,residualCost_whole_block] at balance
  have geom : (1-t)*(∑ b∈range B, t^b)*(1+t)^s=(1-t^B)*(1+t)^s := by
    rw [mul_comm (1-t) (∑ b∈range B, t^b),geom_sum_mul_neg]
  have hone : 1≤(1+t)^s := one_le_pow₀ (by linarith)
  have hrem := mul_nonneg (pow_nonneg ht B) (sub_nonneg.mpr hone)
  rw [geom] at balance
  nlinarith

theorem upward_prefix_le (s n : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    1+(∑ x∈range n,
      max 0 (t^(residualCost (s+1) (x+1))-t^(residualCost (s+1) x)))≤(1+t)^s := by
  have hpow : 1≤(2:ℕ)^(s+1) := by positivity
  have hsize : n≤n*2^(s+1) := by nlinarith
  have hsum : (∑ x∈range n,
      max 0 (t^(residualCost (s+1) (x+1))-t^(residualCost (s+1) x)))≤
      ∑ x∈range (n*2^(s+1)),
        max 0 (t^(residualCost (s+1) (x+1))-t^(residualCost (s+1) x)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hsize) (fun _ _ _ => le_max_left _ _)
  exact (add_le_add_left hsum 1).trans (upward_whole_blocks_le s n t ht ht1)

theorem squared_weight (t : ℚ) (n : ℕ) : (t^n)^2=(t^2)^n := by
  rw [←pow_mul,mul_comm n 2,pow_mul]

theorem squared_prefix_sum_le (s n : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t<1) :
    (∑ x∈range n, (t^(residualCost s x))^2)≤(1+t^2)^s/(1-t^2) := by
  simp_rw [squared_weight]
  exact weighted_prefix_sum_le s n (t^2) (sq_nonneg t) (by nlinarith)

theorem upward_squared_prefix_le (s n : ℕ) (t : ℚ) (ht : 0≤t) (ht1 : t≤1) :
    1+(∑ x∈range n,
      max 0 ((t^(residualCost (s+1) (x+1)))^2-(t^(residualCost (s+1) x))^2))≤(1+t^2)^s := by
  simp_rw [squared_weight]
  exact upward_prefix_le s n (t^2) (sq_nonneg t) (by nlinarith)

theorem residual_set_weight_bound (s m : ℕ) (U : Finset ℕ)
    (t : ℚ) (ht : 0<t) (ht1 : t≤1) (hU : ∀ x∈U, residualCost s x≤m) :
    (U.card:ℚ)≤(t^m)⁻¹*(∑ x∈U, t^(residualCost s x)) := by
  calc
    _ = ∑ _x∈U, (1:ℚ) := by simp
    _ ≤ ∑ x∈U, (t^m)⁻¹*t^(residualCost s x) := by
      apply sum_le_sum
      intro x hx
      have hp := pow_le_pow_of_le_one ht.le ht1 (hU x hx)
      have hdiv : (1:ℚ)≤t^(residualCost s x)/(t^m) :=
        (le_div_iff₀ (pow_pos ht m)).2 (by simpa using hp)
      simpa only [div_eq_mul_inv,mul_comm] using hdiv
    _ = _ := (mul_sum ..).symm

end IndependentCoins489584.WeightedBinary

#print axioms IndependentCoins489584.WeightedBinary.weighted_block_sum
#print axioms IndependentCoins489584.WeightedBinary.weighted_prefix_sum_le
#print axioms IndependentCoins489584.WeightedBinary.downward_block_sum
#print axioms IndependentCoins489584.WeightedBinary.upward_prefix_le
#print axioms IndependentCoins489584.WeightedBinary.squared_prefix_sum_le
#print axioms IndependentCoins489584.WeightedBinary.upward_squared_prefix_le
#print axioms IndependentCoins489584.WeightedBinary.residual_set_weight_bound
