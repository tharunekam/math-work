import AffineCapacity
import Mathlib.Data.Nat.Choose.Bounds

/-! Dyadic prime counts and reciprocal budgets for the canonical covering length. -/

namespace Fleet687.DyadicWheel

open Finset Nat Fleet687.AffineCapacity

def tail (z x : ℕ) : Finset ℕ := (primesLE x).filter (fun p => z < p)

noncomputable def mass (z x : ℕ) : ℝ := ∑ p ∈ tail z x, (p : ℝ)⁻¹

private theorem mass_self (z : ℕ) : mass z z = 0 := by
  have empty : tail z z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p member
    obtain ⟨prime, large⟩ := mem_filter.mp member
    exact (not_lt_of_ge (mem_primesLE.mp prime).1) large
  rw [mass, empty, sum_empty]

private theorem mass_add {z a b : ℕ} (za : z ≤ a) (ab : a ≤ b) :
    mass z b = mass z a + mass a b := by
  have split : tail z b = tail z a ∪ tail a b := by
    ext p
    by_cases prime : p.Prime
    · simp only [tail, mem_filter, mem_primesLE, mem_union, prime, and_true]
      omega
    · simp only [tail, mem_filter, mem_primesLE, mem_union, prime, and_false, false_and, or_false]
  have dis : Disjoint (tail z a) (tail a b) := by
    refine disjoint_left.mpr ?_
    intro p left right
    have low := (mem_primesLE.mp (mem_filter.mp left).1).1
    exact (not_lt_of_ge low) (mem_filter.mp right).2
  unfold mass
  rw [split, sum_union dis]

/-- The product of primes in a dyadic block divides its central binomial coefficient. -/
theorem dyadic_tail_card (m : ℕ) :
    m * (tail (2 ^ m) (2 ^ (m + 1))).card ≤ 2 * 2 ^ m := by
  let q := 2 ^ m
  let P := tail q (q + q)
  have divides : (∏ p ∈ P, p) ∣ (q + q).choose q := by
    apply Finset.prod_primes_dvd
    · intro p member
      exact (prime_of_mem_primesLE (mem_filter.mp member).1).prime
    · intro p member
      obtain ⟨bound, large⟩ := mem_filter.mp member
      obtain ⟨small, prime⟩ := mem_primesLE.mp bound
      exact prime.dvd_choose_add large large small
  have lower : q ^ P.card ≤ ∏ p ∈ P, p := by
    calc
      _ = ∏ _p ∈ P, q := by simp
      _ ≤ _ := prod_le_prod' fun _ hp => (mem_filter.mp hp).2.le
  have powers : 2 ^ (m * P.card) ≤ 2 ^ (q + q) := by
    calc
      _ = q ^ P.card := pow_mul _ _ _
      _ ≤ ∏ p ∈ P, p := lower
      _ ≤ (q + q).choose q := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right q q)) divides
      _ ≤ _ := Nat.choose_le_two_pow _ _
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powers
  simpa only [Nat.two_pow_succ, two_mul, P, q] using exponents

/-- The primes in one dyadic block have reciprocal mass bounded by the size of that block. -/
theorem mass_le_card_div {z x : ℕ} (pos : 0 < z) :
    mass z x ≤ ((tail z x).card : ℝ) / z := by
  have pz : (0 : ℝ) < z := by exact_mod_cast pos
  calc
    _ ≤ ∑ _p ∈ tail z x, (z : ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have order : (z : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.le
      have reciprocal : (1 : ℝ) / p ≤ 1 / z :=
        (div_le_div_iff₀ (pz.trans_le order) pz).mpr (by simpa only [one_mul] using order)
      simpa only [one_div] using reciprocal
    _ = _ := by simp [div_eq_mul_inv, nsmul_eq_mul]

/-- Reciprocal prime mass in one dyadic shell is at most 2/m. -/
theorem shell_mass (m : ℕ) (positive : 0 < m) :
    mass (2^m) (2^(m+1)) ≤ 2 / (m : ℝ) := by
  let K := (tail (2^m) (2^(m+1))).card
  have mp : 0 < (m : ℝ) := by exact_mod_cast positive
  calc
    _ ≤ (K : ℝ) / ((2^m : ℕ) : ℝ) := mass_le_card_div (by positivity)
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) mp).mpr
      have scaled : (m : ℝ) * (K : ℝ) ≤ 2 * ((2^m : ℕ) : ℝ) := by exact_mod_cast dyadic_tail_card m
      nlinarith only [scaled]

/-- The primes between 2^a and 2^(2a) have total reciprocal weight at most two. -/
theorem doubling_shell_mass (a : ℕ) (positive : 0 < a) :
    mass (2^a) (2^(2*a)) ≤ 2 := by
  have ap : 0 < (a : ℝ) := by exact_mod_cast positive
  have one (i : ℕ) : mass (2^(a+i)) (2^(a+i+1)) ≤ 2 / (a : ℝ) := by
    apply (shell_mass (a+i) (by omega)).trans
    apply div_le_div_of_nonneg_left (by norm_num) ap
    exact_mod_cast (Nat.le_add_right a i)
  have partial_sum (k : ℕ) : mass (2^a) (2^(a+k)) ≤ (k : ℝ) * (2 / (a : ℝ)) := by
    induction k with
    | zero => simp [mass_self]
    | succ k ih =>
      have low : (2 : ℕ)^a ≤ 2^(a+k) := Nat.pow_le_pow_right (by decide) (by omega)
      have high : (2 : ℕ)^(a+k) ≤ 2^(a+k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show a+(k+1)=a+k+1 by omega, mass_add low high]
      calc
        _ ≤ (k : ℝ) * (2 / (a : ℝ)) + 2 / (a : ℝ) := add_le_add ih (one k)
        _ = _ := by push_cast; ring
  rw [two_mul]
  calc
    _ ≤ (a : ℝ) * (2 / (a : ℝ)) := partial_sum a
    _ = 2 := by field_simp

/-- Summing j successive dyadic blocks after 2^(4j) costs at most one half. -/
theorem mass_four_fifths (j : ℕ) (positive : 0 < j) :
    mass (2 ^ (4 * j)) (2 ^ (5 * j)) ≤ 1 / 2 := by
  have jr : 0 < (j : ℝ) := by exact_mod_cast positive
  have block (i : ℕ) :
      mass (2 ^ (4 * j + i)) (2 ^ (4 * j + i + 1)) ≤ 1 / (2 * (j : ℝ)) := by
    let m := 4 * j + i
    let K := (tail (2 ^ m) (2 ^ (m + 1))).card
    have count : m * K ≤ 2 * 2 ^ m := dyadic_tail_card m
    have four : 4 * j * K ≤ 2 * 2 ^ m :=
      (Nat.mul_le_mul_right K (show 4 * j ≤ m by dsimp [m]; omega)).trans count
    have two : 2 * j * K ≤ 2 ^ m := by
      have eqn : 4 * j * K = 2 * (2 * j * K) := by ring
      rw [eqn] at four
      omega
    calc
      _ ≤ (K : ℝ) / ((2 ^ m : ℕ) : ℝ) := mass_le_card_div (by positivity)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have scaled : 2 * (j : ℝ) * (K : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast two
        nlinarith only [scaled]
  have partialSum (k : ℕ) :
      mass (2 ^ (4 * j)) (2 ^ (4 * j + k)) ≤ (k : ℝ) / (2 * (j : ℝ)) := by
    induction k with
    | zero => simp [mass_self]
    | succ k ih =>
      have low : (2 : ℕ) ^ (4 * j) ≤ 2 ^ (4 * j + k) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have high : (2 : ℕ) ^ (4 * j + k) ≤ 2 ^ (4 * j + k + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 4 * j + (k + 1) = 4 * j + k + 1 by omega, mass_add low high]
      calc
        _ ≤ (k : ℝ) / (2 * (j : ℝ)) + 1 / (2 * (j : ℝ)) := add_le_add ih (block k)
        _ = _ := by push_cast; ring
  rw [show 5 * j = 4 * j + j by omega]
  calc
    _ ≤ (j : ℝ) / (2 * (j : ℝ)) := partialSum j
    _ = 1 / 2 := (div_eq_div_iff (by positivity) (by norm_num)).mpr (by ring)

/-- An unconditional uniform bound for all cutoffs in each interval [0,2^(5j)]. -/
theorem Y_below_dyadic_window {x j : ℕ} (positive : 0 < j) (cutoff : x ≤ 2 ^ (5 * j)) :
    Erdos687.Y x < (2 * (2 ^ (5 * j) + 1) + 1) * 4 ^ (2 ^ (4 * j)) := by
  let z := (2 : ℕ) ^ (4 * j)
  let X := (2 : ℕ) ^ (5 * j)
  let P := tail z X
  have cost : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 1 / 2 := mass_four_fifths j positive
  have window := Y_lt_wheel_window_of_le (z := z) cutoff (capacity_budget_of_inverse_sum P cost)
  have subset : P ⊆ range (X + 1) := by
    intro p member
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_primesLE.mp (mem_filter.mp member).1).1)
  have card : P.card ≤ X + 1 := by simpa using card_le_card subset
  exact window.trans_le (Nat.mul_le_mul (by omega) (primorial_le_four_pow z))

/-- An explicit subexponential bound for every cutoff at least two. The fifth
power inequality places the exponent below sixteen times the four-fifths power
of the cutoff, without introducing any real-valued rounding convention. -/
theorem Y_subexponential_all_cutoffs (x : ℕ) (hx : 2 ≤ x) :
    ∃ z : ℕ, z ^ 5 < 2 ^ 20 * x ^ 4 ∧ Erdos687.Y x < (64 * x + 1) * 4 ^ z := by
  have self_lt (k : ℕ) : k < 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  have exists_j : ∃ j : ℕ, x ≤ 2 ^ (5 * j) :=
    ⟨x, (self_lt x).le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  let j := Nat.find exists_j
  have upper : x ≤ 2 ^ (5 * j) := Nat.find_spec exists_j
  have positive : 0 < j := by
    by_contra! fail
    have zero : j = 0 := by omega
    rw [zero] at upper
    norm_num at upper
    omega
  let w := (2 : ℕ) ^ (5 * (j - 1))
  have lower : w < x :=
    Nat.lt_of_not_ge (Nat.find_min exists_j (show j - 1 < j by omega))
  have top : (2 : ℕ) ^ (5 * j) = 32 * w := by
    calc
      _ = 2 ^ (5 + 5 * (j - 1)) := congrArg (fun n : ℕ => 2 ^ n) (by omega)
      _ = 2 ^ 5 * 2 ^ (5 * (j - 1)) := pow_add _ _ _
      _ = 32 * w := rfl
  let z := (2 : ℕ) ^ (4 * j)
  have power_eq : z ^ 5 = 2 ^ 20 * w ^ 4 := by
    calc
      _ = 2 ^ ((4 * j) * 5) := (pow_mul 2 (4 * j) 5).symm
      _ = 2 ^ (20 + (5 * (j - 1)) * 4) := congrArg (fun n : ℕ => 2 ^ n) (by omega)
      _ = 2 ^ 20 * 2 ^ ((5 * (j - 1)) * 4) := pow_add _ _ _
      _ = 2 ^ 20 * w ^ 4 := congrArg (fun n : ℕ => 2 ^ 20 * n) (pow_mul 2 (5 * (j - 1)) 4)
  refine ⟨z, ?_, ?_⟩
  · rw [power_eq]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mpr lower)
      (by decide)
  · apply (Y_below_dyadic_window positive upper).trans_le
    apply Nat.mul_le_mul_right
    rw [top]
    omega

end Fleet687.DyadicWheel

#print axioms Fleet687.DyadicWheel.dyadic_tail_card
#print axioms Fleet687.DyadicWheel.mass_le_card_div
#print axioms Fleet687.DyadicWheel.mass_four_fifths
#print axioms Fleet687.DyadicWheel.Y_below_dyadic_window
#print axioms Fleet687.DyadicWheel.Y_subexponential_all_cutoffs

#print axioms Fleet687.DyadicWheel.shell_mass
#print axioms Fleet687.DyadicWheel.doubling_shell_mass
