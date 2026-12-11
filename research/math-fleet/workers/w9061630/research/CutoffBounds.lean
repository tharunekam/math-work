import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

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
