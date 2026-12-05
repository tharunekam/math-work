import FormalConjectures.ErdosProblems.«1191»

/-! # Low critical density forces large elements at dyadic ranks -/

namespace W69RankConverse

open Filter Set

/-- The first `r` positive-index marks all contribute to the count at and after `a r`. -/
theorem rank_le_prefix_count (a : ℕ → ℕ) (ha : StrictMono a)
    {r x : ℕ} (hx : a r ≤ x) : r ≤ (range a ∩ Icc 1 x).ncard := by
  classical
  let f := fun i : ℕ => a (i + 1)
  have hf : Function.Injective f := by
    intro i j hij
    have he : i + 1 = j + 1 := ha.injective hij
    omega
  let S := (Finset.range r).image f
  have hs : (S : Set ℕ) ⊆ range a ∩ Icc 1 x := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hpos : 0 < a (i + 1) := (Nat.zero_le _).trans_lt (ha (Nat.lt_succ_self i))
    exact ⟨⟨i + 1, rfl⟩, hpos, (ha.monotone (Finset.mem_range.mp hi)).trans hx⟩
  calc
    r = (S : Set ℕ).ncard := by
      rw [Set.ncard_coe_finset, show S = (Finset.range r).image f from rfl,
        Finset.card_image_of_injective _ hf, Finset.card_range]
    _ ≤ _ := Set.ncard_le_ncard hs ((Set.finite_Icc _ _).subset inter_subset_right)

/-- Every increasing sequence with zero critical lower density has arbitrarily late
dyadic-rank marks further than any fixed multiple of rank squared times log rank.
The choice of rank is made from the population at the small-density cutoff. -/
theorem escaping_dyadic_marks_of_liminf_zero (a : ℕ → ℕ) (ha : StrictMono a)
    (hz : liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((range a ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ)))
      atTop = 0) :
    ∀ d N : ℕ, 0 < d → ∃ k ≥ N, d * k * (2 ^ k) ^ 2 < a (2 ^ k) := by
  intro d N hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e := Real.sqrt (Real.log 2 / (8 * (d : ℝ)))
  have he : 0 < e := Real.sqrt_pos.2 (div_pos hl2 (by positivity))
  have heq : e ^ 2 = Real.log 2 / (8 * (d : ℝ)) := Real.sq_sqrt (by positivity)
  have hf : ∃ᶠ x : ℕ in atTop, ENNReal.ofReal
      ((range a ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ))
        < ENNReal.ofReal e := by
    apply Filter.frequently_lt_of_liminf_lt (by isBoundedDefault)
    rw [hz]
    exact ENNReal.ofReal_pos.mpr he
  obtain ⟨x, hx, hsmall⟩ := Filter.frequently_atTop.mp hf (max 2 (a (2 ^ N)))
  let m := (range a ∩ Icc 1 x).ncard
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hmx : m ≤ x := by
    calc
      m ≤ (Set.Icc 1 x).ncard := Set.ncard_le_ncard inter_subset_right (Set.finite_Icc _ _)
      _ = x := by rw [← Finset.coe_Icc, Set.ncard_coe_finset]; simp
  have hNm : 2 ^ N ≤ m := rank_le_prefix_count a ha ((le_max_right _ _).trans hx)
  have hm : 0 < m := (by positivity : 0 < (2 : ℕ) ^ N).trans_le hNm
  let j := Nat.log 2 m
  let k := j + 1
  have hjm : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have hmk : m < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hNk : N ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2) hNm).trans (Nat.le_succ j)
  have hxa : x < a (2 ^ k) := by
    by_contra! hle
    exact (not_lt_of_ge (rank_le_prefix_count a ha hle)) hmk
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hxl : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  have hs : (m : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) < e :=
    (ENNReal.ofReal_lt_ofReal_iff he).mp hsmall
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
    div_lt_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < (x : ℝ)))] at hs
  have hsquare : (m : ℝ) ^ 2 * Real.log x < e ^ 2 * x := by
    apply (Real.sqrt_lt_sqrt_iff (mul_nonneg (sq_nonneg _) hxl)).mp
    simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m),
      Real.sqrt_sq he.le] using hs
  have hpow : (2 : ℝ) ^ j ≤ x := by exact_mod_cast hjm.trans hmx
  have hjlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ j) hpow
  rw [Real.log_pow] at hjlog
  have hklog : (k : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
    simp only [k, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hxR]
  have hrank : (2 : ℝ) ^ k ≤ 2 * m := by
    rw [show k = j + 1 from rfl, pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hjm) (by norm_num)
  have hl : ((d : ℝ) * k * ((2 : ℝ) ^ k) ^ 2) * Real.log 2 < (x : ℝ) * Real.log 2 := by
    calc
      _ = ((d : ℝ) * ((2 : ℝ) ^ k) ^ 2) * ((k : ℝ) * Real.log 2) := by ring
      _ ≤ ((d : ℝ) * (2 * (m : ℝ)) ^ 2) * (2 * Real.log x) := by gcongr
      _ = (8 * (d : ℝ)) * ((m : ℝ) ^ 2 * Real.log x) := by ring
      _ < (8 * (d : ℝ)) * (e ^ 2 * x) := mul_lt_mul_of_pos_left hsquare (by positivity)
      _ = (x : ℝ) * Real.log 2 := by
        rw [heq]
        field_simp [hdR.ne'] <;> ring
  have ht : (d : ℝ) * k * ((2 : ℝ) ^ k) ^ 2 < x := by
    by_contra! hle
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hle hl2.le)) hl
  have htN : d * k * (2 ^ k) ^ 2 < x := by exact_mod_cast ht
  exact ⟨k, hNk, htN.trans hxa⟩

end W69RankConverse
