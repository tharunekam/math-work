import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3
import Mathlib

/-! A first-moment lower bound for sums of consecutive odd primes. -/

-- Credit: @tharunekam


/-
Copyright (c) the PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PrimeNumberTheoremAnd/IEANTN/Mertens.lean at 55270df807213fc3584523d09e0311d7dc073ff5.
-/

/- Bounded error for the weighted prime sum used in the first-moment estimate. -/

namespace Erdos358FirstMoment.Mertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)

lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring

theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]

/-- At integral cutoffs the logarithmically weighted reciprocal prime sum
differs from log by a fixed constant. -/
theorem integer_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |(∑ p ∈ Ioc 0 m with p.Prime, Real.log p / (p:ℝ)) - Real.log m| ≤ C := by
  refine ⟨Real.log 4 + 7 + |E₁|, by positivity, ?_⟩
  intro m hm
  have hx : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu := E₁p.le hx
  have hl := E₁p.ge hx
  simp only [E₁p,Nat.floor_natCast] at hu hl
  rw [abs_le]
  constructor
  · linarith [le_abs_self E₁, Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  · linarith [abs_nonneg E₁]

end Erdos358FirstMoment.Mertens

namespace Erdos358FirstMoment

/-- Convert the log-weighted bounds on the two prime intervals to a single
strictly super-half reciprocal mass. -/
theorem two_interval_margin {L C A B : ℝ} (hL : 0 < L) (herr : 4*C ≤ L)
    (hA : 24*L-2*C ≤ 76*L*A) (hB : 23*L-2*C ≤ 99*L*B) :
    53/100 ≤ A+B := by
  by_contra! h
  have bad := mul_lt_mul_of_pos_left h hL
  nlinarith only [hL,herr,hA,hB,bad]

end Erdos358FirstMoment

/- The two disjoint prime intervals that give more than half a unit of reciprocal mass. -/

namespace Erdos358FirstMoment

open Filter Finset

def primesBetween (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

noncomputable def logMass (a b : ℕ) : ℝ :=
  ∑ p ∈ primesBetween a b, Real.log p / (p:ℝ)

noncomputable def recipMass (a b : ℕ) : ℝ :=
  ∑ p ∈ primesBetween a b, 1 / (p:ℝ)

theorem sum_split {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ p ∈ primesBetween a c, f p) =
      (∑ p ∈ primesBetween a b, f p) + ∑ p ∈ primesBetween b c, f p := by
  classical
  have dis : Disjoint (primesBetween a b) (primesBetween b c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [primesBetween,Finset.mem_filter,Finset.mem_Ioc] at hp hq
    omega
  have cover : primesBetween a c = primesBetween a b ∪ primesBetween b c := by
    ext p
    simp only [Finset.mem_union,primesBetween,Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hap,hpc⟩,prime⟩
      by_cases hpb : p ≤ b
      · exact Or.inl ⟨⟨hap,hpb⟩,prime⟩
      · exact Or.inr ⟨⟨by omega,hpc⟩,prime⟩
    · rintro (⟨⟨h1,h2⟩,hp⟩|⟨⟨h1,h2⟩,hp⟩)
      · exact ⟨⟨h1,h2.trans hbc⟩,hp⟩
      · exact ⟨⟨hab.trans_lt h1,h2⟩,hp⟩
  rw [cover,Finset.sum_union dis]

theorem logMass_le (a b : ℕ) : logMass a b ≤ Real.log b * recipMass a b := by
  unfold logMass recipMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hI,hP⟩ := Finset.mem_filter.mp hp
  have hbp := (Finset.mem_Ioc.mp hI).2
  have hpr : 0 < (p:ℝ) := by exact_mod_cast hP.pos
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (Real.log_le_log hpr (by exact_mod_cast hbp)) hpr.le

theorem weighted_span {C : ℝ}
    (hc : ∀ m : ℕ, 1 ≤ m → |logMass 0 m - Real.log m| ≤ C)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) :
    ((b:ℝ)-(a:ℝ))*Real.log n-2*C ≤
      ((b:ℝ)*Real.log n)*recipMass (n^a) (n^b) := by
  have npos : 0<n := by omega
  have error (k : ℕ) : |logMass 0 (n^k) - (k:ℝ)*Real.log n| ≤ C := by
    simpa only [Nat.cast_pow,Real.log_pow] using
      hc (n^k) (Nat.pow_pos npos)
  have low := (abs_le.mp (error b)).1
  have high := (abs_le.mp (error a)).2
  have add : logMass 0 (n^b) = logMass 0 (n^a) + logMass (n^a) (n^b) :=
    sum_split _ (Nat.zero_le _) (Nat.pow_le_pow_right npos hab)
  have diff : ((b:ℝ)-(a:ℝ))*Real.log n-2*C ≤ logMass (n^a) (n^b) := by
    linarith only [low,high,add]
  apply diff.trans
  simpa only [Nat.cast_pow,Real.log_pow] using logMass_le (n^a) (n^b)

/-- All sufficiently large integral scales have reciprocal prime mass at least
53/100 between their fifty-second and ninety-ninth powers. -/
theorem eventually_prime_window :
    ∀ᶠ n : ℕ in atTop, (53:ℝ)/100 ≤ recipMass (n^52) (n^99) := by
  obtain ⟨C,_,hc⟩ := Mertens.integer_weight_bound
  have log_inf : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [log_inf.eventually_ge_atTop (max (4*C) 1),eventually_ge_atTop (2:ℕ)]
    with n hL hn
  have hp : 0<n := by omega
  have Lpos : 0 < Real.log (n:ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hL)
  have herr : 4*C ≤ Real.log (n:ℝ) := (le_max_left _ _).trans hL
  have hC : ∀ m : ℕ, 1 ≤ m → |logMass 0 m-Real.log m| ≤ C := hc
  have A := weighted_span hC (show 1≤n by omega) (by decide : 52≤76)
  have B := weighted_span hC (show 1≤n by omega) (by decide : 76≤99)
  norm_num at A B
  have join : recipMass (n^52) (n^99) =
      recipMass (n^52) (n^76) + recipMass (n^76) (n^99) :=
    sum_split _ (Nat.pow_le_pow_right hp (by decide : 52≤76))
      (Nat.pow_le_pow_right hp (by decide : 76≤99))
  rw [join]
  apply two_interval_margin Lpos herr <;> linarith only [A,B]

end Erdos358FirstMoment

namespace Erdos358Cutoff

open Finset

/-- Every nonnegative integer belongs to a unique interval between successive hundredth powers.
The witness asserted here also respects an external lower threshold. -/
theorem exists_cutoff (N x : ℕ) (hNx : N ^ 100 ≤ x) :
    ∃ n : ℕ, N ≤ n ∧ n ^ 100 ≤ x ∧ x < (n + 1) ^ 100 := by
  classical
  have hex : ∃ t : ℕ, x < (t + 1) ^ 100 := by
    refine ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) ?_⟩
    have hp : 0 < (x + 1) ^ 99 := by positivity
    calc
      x + 1 ≤ (x + 1) * (x + 1) ^ 99 := by
        simpa using Nat.mul_le_mul_left (x + 1) hp
      _ = (x + 1) ^ 100 := by ring
  let n := Nat.find hex
  have upper : x < (n + 1) ^ 100 := Nat.find_spec hex
  have lower : n ^ 100 ≤ x := by
    cases hn : n with
    | zero => simp
    | succ m =>
      have hm : m < Nat.find hex := by change m < n; omega
      exact le_of_not_gt (Nat.find_min hex hm)
  refine ⟨n, ?_, lower, upper⟩
  by_contra h
  have hn : n + 1 ≤ N := by omega
  have hp := Nat.pow_le_pow_left hn 100
  omega

/-- The coarse bound by a 101st power saves a full factor of n in the block length. -/
theorem cutoff_upper {n x : ℕ} (hn : 2 ^ 100 ≤ n) (hx : x < (n + 1) ^ 100) :
    x < n ^ 101 := by
  have hpos : 1 ≤ n := by omega
  calc
    x < (n + 1) ^ 100 := hx
    _ ≤ (2 * n) ^ 100 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 100 * n ^ 100 := mul_pow _ _ _
    _ ≤ n * n ^ 100 := Nat.mul_le_mul_right _ hn
    _ = n ^ 101 := by ring

theorem block_length_le {n x p : ℕ} (hn : 2 ^ 100 ≤ n)
    (hx : x < (n + 1) ^ 100) (hp : n ^ 52 < p) :
    (x - 1) / p ≤ n ^ 49 := by
  have hpos : 0 < p := by omega
  have hxp : x < n ^ 49 * p := calc
    x < n ^ 101 := cutoff_upper hn hx
    _ = n ^ 49 * n ^ 52 := by ring
    _ ≤ n ^ 49 * p := Nat.mul_le_mul_left _ hp.le
  have hlt : x - 1 < n ^ 49 * p := by omega
  exact (Nat.div_lt_iff_lt_mul hpos).2 hlt |>.le

theorem upper_prime_lt {n x p : ℕ} (hn : 2 ≤ n) (hx : n ^ 100 ≤ x)
    (hp : p ≤ n ^ 99) : p < x := by
  have hpos : 0 < n ^ 99 := pow_pos (by omega) _
  have hn1 : 1 < n := by omega
  calc
    p ≤ n ^ 99 := hp
    _ = n ^ 99 * 1 := (Nat.mul_one _).symm
    _ < n ^ 99 * n := Nat.mul_lt_mul_of_pos_left hn1 hpos
    _ = n ^ 100 := by ring
    _ ≤ x := hx

/-- The positive block lengths are 1 through (x-1)/p. One floor costs at most one. -/
theorem floor_term {x p : ℕ} (hp : 0 < p) :
    (x : ℝ) * (p : ℝ)⁻¹ ≤ (((x - 1) / p : ℕ) : ℝ) + 1 := by
  have hdiv := Nat.div_add_mod (x - 1) p
  have hmod := Nat.mod_lt (x - 1) hp
  have hn : x ≤ (((x - 1) / p) + 1) * p := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((x - 1) / p)]
    omega
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (show (0 : ℝ) < p by exact_mod_cast hp)).2
  exact_mod_cast hn

theorem reciprocal_to_floor (P : Finset ℕ) (x : ℕ)
    (hpos : ∀ p ∈ P, 0 < p) (hsize : 50 * P.card ≤ x)
    (hmass : (13 : ℝ) / 25 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) :
    x ≤ 2 * ∑ p ∈ P, (x - 1) / p := by
  have hs : (x : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹) ≤
      ((∑ p ∈ P, (x - 1) / p : ℕ) : ℝ) + P.card := by
    rw [Finset.mul_sum]
    calc
      (∑ p ∈ P, (x : ℝ) * (p : ℝ)⁻¹) ≤
          ∑ p ∈ P, ((((x - 1) / p : ℕ) : ℝ) + 1) :=
        Finset.sum_le_sum fun p hp => floor_term (x:=x) (hpos p hp)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hm := mul_le_mul_of_nonneg_left hmass (show (0 : ℝ) ≤ x by positivity)
  have hc : 50 * (P.card : ℝ) ≤ (x : ℝ) := by exact_mod_cast hsize
  have hfinal : (x : ℝ) ≤ 2 * ((∑ p ∈ P, (x - 1) / p : ℕ) : ℝ) := by linarith
  exact_mod_cast hfinal

theorem window_card_budget {n x : ℕ} (P : Finset ℕ) (hn : 50 ≤ n)
    (hx : n ^ 100 ≤ x) (hP : ∀ p ∈ P, 0 < p ∧ p ≤ n ^ 99) :
    50 * P.card ≤ x := by
  have hsub : P ⊆ Icc 1 (n ^ 99) := by
    intro p hp
    exact mem_Icc.mpr ⟨(hP p hp).1, (hP p hp).2⟩
  have hc : P.card ≤ n ^ 99 := by simpa using Finset.card_le_card hsub
  calc
    50 * P.card ≤ n * n ^ 99 := Nat.mul_le_mul hn hc
    _ = n ^ 100 := by ring
    _ ≤ x := hx

/-- An elementary corollary of Chebyshev's explicit lower bound. -/
theorem prime_count_lower {n : ℕ} (hn : 100 ≤ n) :
    2 * n ^ 49 ≤ Nat.primeCounting (n ^ 52) := by
  have hn2 : 2 ≤ n := by omega
  have hr : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have h52 : 0 < n ^ 52 := pow_pos (by omega) _
  have h53 : n ^ 52 + 1 ≤ n ^ 53 := calc
    n ^ 52 + 1 ≤ n ^ 52 + n ^ 52 := by omega
    _ = 2 * n ^ 52 := by ring
    _ ≤ n * n ^ 52 := Nat.mul_le_mul_right _ hn2
    _ = n ^ 53 := by ring
  have h49 : 0 < n ^ 49 := pow_pos (by omega) _
  have h50 : n ≤ n ^ 50 := calc
    n ≤ n * n ^ 49 := by simpa using Nat.mul_le_mul_left n h49
    _ = n ^ 50 := by ring
  have hsmall : (n : ℝ) ≤ (n : ℝ) ^ 50 := by exact_mod_cast h50
  have hsquare : (400 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 100)]
  have hbig : 400 * (n : ℝ) ^ 50 ≤ (n : ℝ) ^ 52 := calc
    400 * (n : ℝ) ^ 50 ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 50 :=
      mul_le_mul_of_nonneg_right hsquare (by positivity)
    _ = _ := by ring
  have half : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hlinn : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
  have hsmalllog : Real.log ((n : ℝ)^52 + 1) ≤ 53 * (n : ℝ) := calc
    Real.log ((n : ℝ)^52 + 1) ≤ Real.log ((n : ℝ)^53) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h53)
    _ = 53 * Real.log (n : ℝ) := by norm_num [Real.log_pow]
    _ ≤ _ := by linarith
  have hden : 0 < Real.log ((n : ℝ)^52) := by
    rw [Real.log_pow]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hlog : Real.log ((n : ℝ)^52) ≤ 52 * (n : ℝ) := calc
    _ = 52 * Real.log (n : ℝ) := by norm_num [Real.log_pow]
    _ ≤ _ := by linarith
  have hprod : 2 * (n : ℝ)^49 * Real.log ((n : ℝ)^52) ≤ 104 * (n : ℝ)^50 := calc
    _ ≤ 2 * (n : ℝ)^49 * (52 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring
  have hhalf := mul_le_mul_of_nonneg_left half (show 0 ≤ (n : ℝ)^52 by positivity)
  have hmain : 2 * (n : ℝ)^49 ≤
      ((n : ℝ)^52 * Real.log 2 - Real.log ((n : ℝ)^52 + 1)) / Real.log ((n : ℝ)^52) := by
    apply (le_div_iff₀ hden).2
    linarith only [hhalf,hprod,hbig,hsmalllog,hsmall,hr]
  have hcheb : ((n : ℝ)^52 * Real.log 2 - Real.log ((n : ℝ)^52 + 1)) /
        Real.log ((n : ℝ)^52) ≤ (Nat.primeCounting (n^52) : ℝ) := by
    have castPower : ((n^52 : ℕ) : ℝ) = (n : ℝ)^52 := Nat.cast_pow n 52
    rw [←castPower]
    simpa only [Nat.cast_add,Nat.cast_one] using Chebyshev.pi_ge (n^52)
  exact_mod_cast hmain.trans hcheb

/-- All lengths below the strict cutoff have enough prime predecessors. -/
theorem window_predecessors {n x p : ℕ} (hn : 2 ^ 100 ≤ n)
    (hx : x < (n+1)^100) (hp : n^52 < p) : (x-1)/p ≤ Nat.primeCounting' p := by
  have hb := block_length_le hn hx hp
  have hc := prime_count_lower (n := n) (by omega)
  have hmono : Nat.primeCounting (n^52) ≤ Nat.primeCounting' p :=
    Nat.monotone_primeCounting' hp
  omega

/-- A fixed analytic mass and the standard power window suffice for the full first-moment count. -/
theorem window_floor_mass {n x : ℕ} (P : Finset ℕ) (hn : 50 ≤ n) (hx : n^100 ≤ x)
    (hP : ∀ p ∈ P, 0 < p ∧ p ≤ n^99)
    (hMass : (13 : ℝ)/25 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) :
    x ≤ 2 * ∑ p ∈ P, (x - 1) / p :=
  reciprocal_to_floor P x (fun p hp => (hP p hp).1) (window_card_budget P hn hx hP) hMass

end Erdos358Cutoff

/- Lower bounds on the number of short blocks of consecutive odd primes.
The endpoint indexed by `Nat.primeCounting' p` is the cut just after the prime
`p`, since the cumulative sum uses the prime enumeration starting at index one.
Distinct endpoint primes and positive lengths identify distinct pairs of cuts. -/

namespace Erdos358PrimeBlocks

open Finset

noncomputable def total (b : ℕ) : ℕ := ∑ i ∈ range b, Nat.nth Nat.Prime (i+1)

noncomputable def blocks (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range x) ×ˢ (range x)).filter fun q => q.1 < q.2 ∧ total q.2 - total q.1 < x

/-- Every term of an interval ending at the prime `p` is at most `p`. -/
theorem weight_le_endpoint {p a : ℕ} (hp : p.Prime) (ha : a ≤ Nat.primeCounting' p) :
    total (Nat.primeCounting' p) - total a ≤ (Nat.primeCounting' p - a) * p := by
  have he : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have hsum := sum_range_add_sum_Ico (fun i => Nat.nth Nat.Prime (i+1)) ha
  change total a + _ = total (Nat.primeCounting' p) at hsum
  have hbound : (∑ i ∈ Ico a (Nat.primeCounting' p), Nat.nth Nat.Prime (i+1)) ≤
      ∑ _i ∈ Ico a (Nat.primeCounting' p), p := by
    apply sum_le_sum
    intro i hi
    have h := (mem_Ico.mp hi).2
    exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime) (show i+1 ≤ Nat.primeCounting' p by omega)).trans he.le
  calc
    total (Nat.primeCounting' p)-total a =
        ∑ i ∈ Ico a (Nat.primeCounting' p), Nat.nth Nat.Prime (i+1) := by
      rw [←hsum,Nat.add_sub_cancel_left]
    _ ≤ _ := by simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_id] using hbound

/-- A prime endpoint and any allowable positive length give a short registered block. -/
theorem endpoint_mem {p x j : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hj : 0 < j) (hl : j ≤ (x-1)/p) (he : j ≤ Nat.primeCounting' p) :
    (Nat.primeCounting' p - j, Nat.primeCounting' p) ∈ blocks x := by
  have heq : Nat.nth Nat.Prime (Nat.primeCounting' p) = p := Nat.nth_count hp
  have hcut := Nat.add_two_le_nth_prime (Nat.primeCounting' p)
  rw [heq] at hcut
  have hx : 0 < x := hp.pos.trans_le hpx
  have hab : Nat.primeCounting' p - j < Nat.primeCounting' p := by omega
  have hdiff : Nat.primeCounting' p - (Nat.primeCounting' p - j) = j := by omega
  have hweight := weight_le_endpoint hp (Nat.sub_le (Nat.primeCounting' p) j)
  rw [hdiff] at hweight
  have hjp : j*p ≤ x-1 :=
    (Nat.mul_le_mul_right p hl).trans (Nat.div_mul_le_self (x-1) p)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
    hab, by change total (Nat.primeCounting' p) - total (Nat.primeCounting' p-j) < x; omega⟩

/-- Sum the complete range of lengths by injecting each (prime, length) into its cut pair. -/
theorem sum_div_le_card (S : Finset ℕ) (x : ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hpx : ∀ p ∈ S, p ≤ x)
    (hpred : ∀ p ∈ S, (x-1)/p ≤ Nat.primeCounting' p) :
    (∑ p ∈ S, (x-1)/p) ≤ (blocks x).card := by
  classical
  let source : Finset (Σ _p : ℕ, ℕ) := S.sigma fun p => range ((x-1)/p)
  let cuts (u : Σ _p : ℕ, ℕ) : ℕ × ℕ :=
    (Nat.primeCounting' u.1 - (u.2+1), Nat.primeCounting' u.1)
  calc
    (∑ p ∈ S, (x-1)/p) = source.card := by simp [source, card_sigma]
    _ ≤ (blocks x).card := by
      apply card_le_card_of_injOn cuts
      · rintro ⟨p,j⟩ h
        obtain ⟨hp,hj⟩ := mem_sigma.mp h
        have hj' : j < (x-1)/p := mem_range.mp hj
        exact endpoint_mem (hprime p hp) (hpx p hp) (Nat.succ_pos j) hj' (le_trans (show j+1 ≤ (x-1)/p from hj') (hpred p hp))
      · rintro ⟨p,j⟩ h₁ ⟨q,k⟩ h₂ h
        obtain ⟨hp,hj⟩ := mem_sigma.mp h₁
        obtain ⟨hq,hk⟩ := mem_sigma.mp h₂
        have endEq : Nat.primeCounting' p = Nat.primeCounting' q := congrArg Prod.snd h
        have same : p = q := calc
          p = Nat.nth Nat.Prime (Nat.primeCounting' p) := (Nat.nth_count (hprime p hp)).symm
          _ = Nat.nth Nat.Prime (Nat.primeCounting' q) := congrArg (Nat.nth Nat.Prime) endEq
          _ = q := Nat.nth_count (hprime q hq)
        subst q
        have startEq : Nat.primeCounting' p - (j+1) = Nat.primeCounting' p - (k+1) :=
          congrArg Prod.fst h
        have hj' : j < (x-1)/p := mem_range.mp hj
        have hk' : k < (x-1)/p := mem_range.mp hk
        have enough := hpred p hp
        have sameLength : j = k := by omega
        subst k
        rfl

end Erdos358PrimeBlocks

open Filter Finset

theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3.H1 := by
  change ∀ᶠ x : ℕ in Filter.atTop, x ≤ 2 * (Erdos358PrimeBlocks.blocks x).card
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp Erdos358FirstMoment.eventually_prime_window
  let B := max N (2^100)
  refine Filter.eventually_atTop.mpr ⟨B^100,?_⟩
  intro x hx
  obtain ⟨n,hn,low,high⟩ := Erdos358Cutoff.exists_cutoff B x hx
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have nbig : 2^100 ≤ n := (le_max_right _ _).trans hn
  let P := Erdos358FirstMoment.primesBetween (n^52) (n^99)
  have member {p : ℕ} (hp : p ∈ P) : (n^52<p ∧ p≤n^99) ∧ Nat.Prime p := by
    simpa only [P,Erdos358FirstMoment.primesBetween,Finset.mem_filter,Finset.mem_Ioc] using hp
  have hmass : (13:ℝ)/25 ≤ ∑ p ∈ P, (p:ℝ)⁻¹ := by
    apply (by norm_num : (13:ℝ)/25 ≤ 53/100).trans
    simpa only [P,Erdos358FirstMoment.recipMass,one_div] using hN n hnN
  have many := Erdos358Cutoff.window_floor_mass P (by omega : 50≤n) low
    (fun _ hp => ⟨(member hp).2.pos,(member hp).1.2⟩) hmass
  have counted := Erdos358PrimeBlocks.sum_div_le_card P x
    (fun _ hp => (member hp).2)
    (fun _ hp => (Erdos358Cutoff.upper_prime_lt (by omega : 2≤n) low (member hp).1.2).le)
    (fun _ hp => Erdos358Cutoff.window_predecessors nbig high (member hp).1.1)
  exact many.trans (Nat.mul_le_mul_left 2 counted)
