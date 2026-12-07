import FormalConjectures.ErdosProblems.«1191»

/-! # Upper density bounds from the positions of dyadic-rank elements -/

namespace W69Density

open Filter Set

private theorem normalized_le {m x : ℕ} {e : ℝ} (he : 0 < e) (hx : 1 ≤ x)
    (h : (m : ℝ) ^ 2 * Real.log x ≤ e ^ 2 * x) :
    (m : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ) ≤ e := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x from hx)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, div_mul_eq_mul_div,
    div_le_iff₀ (Real.sqrt_pos.2 hx')]
  simpa only [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m),
    Real.sqrt_sq he.le] using Real.sqrt_le_sqrt h

/-- If the count at the candidate location of the mark of rank `2^k` is at most
`2^k` for arbitrarily large coefficients and ranks, the critical lower density vanishes.
The location uses the logarithm of the rank, independently of the location of the mark. -/
theorem liminf_zero_of_sparse_dyadic_ranks (A : Set ℕ)
    (hs : ∀ d N : ℕ, 0 < d → ∃ k ≥ N,
      (A ∩ Icc 1 (d * k * (2 ^ k) ^ 2)).ncard ≤ 2 ^ k) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ))) atTop = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  rw [zero_add]
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N
  let e : ℝ := ε
  have he : 0 < e := by
    change (0 : ℝ) < (ε : ℝ)
    exact_mod_cast hε
  have he2 : 0 < e ^ 2 := by positivity
  obtain ⟨d, hd⟩ := exists_nat_ge (4 / e ^ 2)
  have hdpos : 0 < d := by exact_mod_cast (div_pos (by norm_num : (0 : ℝ) < 4) he2).trans_le hd
  have hcoeff : 4 ≤ (d : ℝ) * e ^ 2 := (div_le_iff₀ he2).mp hd
  obtain ⟨k, hk, hcount⟩ := hs d (max N d) hdpos
  have hdk : d ≤ k := (le_max_right _ _).trans hk
  have hkpos : 0 < k := hdpos.trans_le hdk
  let x : ℕ := d * k * (2 ^ k) ^ 2
  have hkx : k ≤ x := by
    change k ≤ d * k * (2 ^ k) ^ 2
    calc
      k = 1 * k * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right k hdpos)
        (Nat.succ_le_of_lt (by positivity : 0 < (2 ^ k : ℕ) ^ 2))
  have hxpos : 1 ≤ x := hkpos.trans_le hkx
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hdkR : (d : ℝ) ≤ k := by exact_mod_cast hdk
  have hxR : (x : ℝ) = (d : ℝ) * k * ((2 : ℝ) ^ k) ^ 2 := by simp [x]
  have hlog : Real.log (x : ℝ) ≤ 4 * k := by
    rw [hxR, Real.log_mul (by positivity) (by positivity),
      Real.log_mul hdR.ne' hkR.ne', Real.log_pow, Real.log_pow]
    have h₂ : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hdR, Real.log_le_sub_one_of_pos hkR,
      mul_le_mul_of_nonneg_left h₂ hkR.le]
  have hcountR : ((A ∩ Icc 1 x).ncard : ℝ) ≤ (2 : ℝ) ^ k := by
    dsimp only [x]
    exact_mod_cast hcount
  have hlog0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hxpos)
  have hsquare : ((A ∩ Icc 1 x).ncard : ℝ) ^ 2 * Real.log x ≤ e ^ 2 * x := by
    calc
      _ ≤ ((2 : ℝ) ^ k) ^ 2 * Real.log x := mul_le_mul_of_nonneg_right (by gcongr) hlog0
      _ ≤ ((2 : ℝ) ^ k) ^ 2 * (4 * k) := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
      _ ≤ ((2 : ℝ) ^ k) ^ 2 * (((d : ℝ) * e ^ 2) * k) := by gcongr
      _ = e ^ 2 * x := by rw [hxR]; ring
  refine ⟨x, ((le_max_left N d).trans hk).trans hkx, ENNReal.ofReal_le_of_le_toReal ?_⟩
  simpa [e] using normalized_le he hxpos hsquare

/-- An increasing enumeration reduces the root density to a lower bound on the location
of its dyadic-rank marks. No Sidon hypothesis is needed in this analytic implication. -/
theorem liminf_zero_of_escaping_dyadic_marks (a : ℕ → ℕ) (ha : StrictMono a)
    (h : ∀ d N : ℕ, 0 < d → ∃ k ≥ N, d * k * (2 ^ k) ^ 2 < a (2 ^ k)) :
    liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((range a ∩ Icc 1 x).ncard / (x : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (1 / 2 : ℝ)))
      atTop = 0 := by
  apply liminf_zero_of_sparse_dyadic_ranks
  intro d N hd
  obtain ⟨k, hk, hmark⟩ := h d N hd
  refine ⟨k, hk, ?_⟩
  let S := (Finset.range (2 ^ k)).image a
  have hsub : range a ∩ Icc 1 (d * k * (2 ^ k) ^ 2) ⊆ (S : Set ℕ) := by
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have hindex : n < 2 ^ k := by
      by_contra! hle
      exact (not_lt_of_ge (ha.monotone hle)) (hn.2.trans_lt hmark)
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hindex, rfl⟩
  calc
    _ ≤ (S : Set ℕ).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (2 ^ k)).card := Finset.card_image_le
    _ = 2 ^ k := Finset.card_range _

end W69Density
