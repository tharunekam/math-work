import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The general bound and its two auxiliary lemmas are adapted from the canonical
`proofs/Erdos30.erdos_30.variants.lindstrom.lean` at open-math-agents commit
`0e084ba59e0618ebbf4f271dc080d1a8fd7a082b`. The square specialization below
is used to bound finite chains of exact dyadic growth. -/

namespace W91.CanonicalLindstrom

open Finset

theorem sum_ge_tri (D : Finset ℕ) (hD : ∀ x ∈ D, 1 ≤ x) :
    D.card * (D.card + 1) ≤ 2 * ∑ x ∈ D, x := by
  induction hn : D.card generalizing D with
  | zero => simp
  | succ m ih =>
    have hne : D.Nonempty := card_pos.mp (by omega)
    let M := D.max' hne
    have hM : M ∈ D := max'_mem D hne
    have hle : D.card ≤ M :=
      (card_le_card (t := Icc 1 M) fun x hx => mem_Icc.mpr ⟨hD x hx, le_max' D x hx⟩).trans (by simp)
    have hih := ih (D.erase M) (fun x hx => hD x (mem_of_mem_erase hx)) (by rw [card_erase_of_mem hM, hn]; omega)
    rw [← add_sum_erase _ _ hM]
    nlinarith only [hn, hle, hih]

private theorem triangular_sum (r : ℕ) : ∑ d ∈ Icc 1 r, d = r * (r + 1) / 2 := by
  suffices 2 * ∑ d ∈ Icc 1 r, d = r * (r + 1) by omega
  induction r with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), mul_add, ih]; ring

private theorem telescoping_le {total shifted initial firstPart tail diff cap : ℕ}
    (hd : diff + initial = shifted) (hp : shifted + firstPart = total)
    (ht : initial + tail = total) (hle : tail ≤ cap) : diff ≤ cap := by omega

/-- The exact Lindström inequality for any chosen number of index lags. -/
theorem lag_bound (N r : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) (hr : r < A.card) :
    ((r:ℝ)*A.card-r*(r+1)/2)^2 ≤ r*(r+1)*N := by
  set k := A.card
  have hkr : ¬ k ≤ r := Nat.not_le.mpr hr
  let e := A.orderIsoOfFin rfl
  let a (i : ℕ) : ℕ := if h : i < k then (e ⟨i, h⟩ : ℕ) else 0
  have ha_mono {i j} (hij : i < j) (hj : j < k) : a i < a j := by
    simp only [a, dif_pos (lt_trans hij hj), dif_pos hj]; exact e.strictMono hij
  have ha_mem {i} (hi : i < k) : a i ∈ A := by simp only [a, dif_pos hi]; exact (e ⟨i, hi⟩).2
  have ha_le (i : ℕ) : a i ≤ N := by
    by_cases hi : i < k
    · exact (mem_Icc.mp (hA (ha_mem hi))).2
    · simp [a, hi]
  let P : Finset (Σ _ : ℕ, ℕ) := (Icc 1 r).sigma fun d => range (k - d)
  let df (p : Σ _ : ℕ, ℕ) : ℕ := a (p.2 + p.1) - a p.2
  have hmem {p} (hp : p ∈ P) : 1 ≤ p.1 ∧ p.1 ≤ r ∧ p.2 + p.1 < k := by
    simp only [P, mem_sigma, mem_Icc, mem_range] at hp; omega
  have hinj : Set.InjOn df (P : Set _) := fun p1 h1 p2 h2 heq => by
    have hm1 := hmem (mem_coe.mp h1); have hm2 := hmem (mem_coe.mp h2)
    have hpair := Finset.IsSidon.eq_of_tsub hS (ha_mem hm1.2.2) (ha_mem (by omega))
      (ha_mem hm2.2.2) (ha_mem (by omega)) (ha_mono (by omega) hm1.2.2) (ha_mono (by omega) hm2.2.2) heq
    have h1' : p1.2 + p1.1 = p2.2 + p2.1 := by
      have := hpair.1; simp only [a, dif_pos hm1.2.2, dif_pos hm2.2.2] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    have h2' : p1.2 = p2.2 := by
      have := hpair.2; simp only [a, dif_pos (show p1.2 < k by omega), dif_pos (show p2.2 < k by omega)] at this
      exact congrArg Fin.val (e.injective (Subtype.ext this))
    cases p1; cases p2; simp only at h1' h2'; congr 1; omega
  have htri := triangular_sum r
  have hP_card : P.card = r * k - r * (r + 1) / 2 := by
    rw [card_sigma]; simp only [card_range]
    have h1 : ∑ d ∈ Icc 1 r, (k - d) + ∑ d ∈ Icc 1 r, d = r * k := by
      rw [← sum_add_distrib]
      refine (sum_congr rfl fun d hd => Nat.sub_add_cancel ?_).trans (by simp [Nat.card_Icc])
      have := (mem_Icc.mp hd).2; omega
    rw [htri] at h1; exact eq_tsub_of_add_eq h1
  have h_upper : ∑ p ∈ P, df p ≤ (r * (r + 1) / 2) * N := by
    rw [sum_sigma, ← htri, sum_mul]
    refine sum_le_sum fun d hd => ?_
    have hd1 := (mem_Icc.mp hd).1; have hdr := (mem_Icc.mp hd).2
    have hadd : ∑ j ∈ range (k - d), df ⟨d, j⟩ + ∑ j ∈ range (k - d), a j =
        ∑ j ∈ range (k - d), a (j + d) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j hj => by
        dsimp only [df]
        exact Nat.sub_add_cancel (le_of_lt (ha_mono (by omega) (by rw [mem_range] at hj; omega)))
    have h1 : ∑ j ∈ range (k - d), a (j + d) + ∑ j ∈ range d, a j = ∑ i ∈ range k, a i := by
      have := sum_range_add a d (k - d)
      rw [Nat.add_sub_of_le (by omega)] at this
      rw [this, add_comm]; congr 1; exact sum_congr rfl fun j _ => by ring_nf
    have h2 : ∑ j ∈ range (k - d), a j + ∑ j ∈ range d, a (k - d + j) = ∑ i ∈ range k, a i := by
      have := sum_range_add a (k - d) d; rw [Nat.sub_add_cancel (by omega)] at this; exact this.symm
    have htail : ∑ j ∈ range d, a (k - d + j) ≤ d * N :=
      (sum_le_sum fun j _ => ha_le _).trans_eq (by simp)
    exact telescoping_le hadd h1 h2 htail
  have h_lower := sum_ge_tri (P.image df) fun x hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; have hm := hmem hp
    have := ha_mono (i := p.2) (j := p.2 + p.1) (by omega) hm.2.2; dsimp [df]; omega
  rw [card_image_of_injOn hinj, sum_image fun _ hx _ hy h => hinj hx hy h] at h_lower
  have heven : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hineq : (P.card : ℝ) ^ 2 ≤ r * (r + 1) * N := by
    have hn : P.card * (P.card + 1) ≤ r * (r + 1) * N := by
      calc
        _ ≤ 2 * ∑ p ∈ P, df p := h_lower
        _ ≤ 2 * (r * (r + 1) / 2 * N) := Nat.mul_le_mul_left 2 h_upper
        _ = _ := by rw [← mul_assoc, Nat.mul_div_cancel' heven]
    have : (P.card : ℝ) * (P.card + 1) ≤ r * (r + 1) * N := by exact_mod_cast hn
    nlinarith only [this, Nat.cast_nonneg (α := ℝ) P.card]
  have hP_real : (P.card : ℝ) = r * (k : ℝ) - r * (r + 1) / 2 := by
    have hle : r * (r + 1) / 2 ≤ r * k :=
      (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left r (show r + 1 ≤ k from hr))
    rw [hP_card, Nat.cast_sub hle, Nat.cast_div heven (by norm_num)]; push_cast; ring
  rwa [hP_real] at hineq

private theorem real_lag_upper {k r u y : ℝ}
    (hu : 0 ≤ u) (hy : 0 ≤ y) (hu2 : u ^ 2 = y)
    (hr : 0 < r) (hur : u < r) (hru : r ≤ u + 1)
    (hbound : (r * k - r * (r + 1) / 2) ^ 2 ≤ r * (r + 1) * y ^ 2) :
    k ≤ y + u + 1 := by
  by_contra! hgt
  have hlin : y + u / 2 < k - (r + 1) / 2 := by linarith only [hru, hgt]
  have hlt : r * (y + u / 2) < r * k - r * (r + 1) / 2 := by
    calc
      _ < r * (k - (r + 1) / 2) := mul_lt_mul_of_pos_left hlin hr
      _ = _ := by ring
  have hnn : 0 ≤ r * (y + u / 2) := by positivity
  have hs : (r * (y + u / 2)) ^ 2 < (r * k - r * (r + 1) / 2) ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self hnn hlt
  have hyy : y ^ 2 ≤ r * u * y := by
    calc
      y ^ 2 = (u * u) * y := by rw [← pow_two u, hu2, pow_two]
      _ ≤ (r * u) * y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hur.le hu) hy
  have hcomp : r * (r + 1) * y ^ 2 ≤ (r * (y + u / 2)) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hyy hr.le, sq_nonneg (r * u / 2)]
  exact (not_lt_of_ge (hbound.trans hcomp)) hs

private lemma sidon_lindstrom (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0; simp [subset_empty.mp (by simpa using hA)]
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  set k := A.card; set u : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ); set r : ℕ := ⌊u⌋₊ + 1
  have hu_nn : 0 ≤ u := by positivity
  have hr_gt : u < r := by exact_mod_cast Nat.lt_floor_add_one u
  have hr_le : (r : ℝ) ≤ u + 1 := by have := Nat.floor_le hu_nn; push_cast [r]; linarith
  by_cases hkr : k ≤ r
  · have : (k : ℝ) ≤ r := Nat.cast_le.mpr hkr; linarith [Real.sqrt_nonneg N]
  have hineq := lag_bound N r A hA hS (by omega)
  change ((r:ℝ)*k-r*(r+1)/2)^2 ≤ _ at hineq
  have hu2 : u ^ 2 = (N : ℝ).sqrt := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast u 2, ← Real.rpow_mul hNreal.le]
    norm_num
  have hsqN : (N : ℝ).sqrt ^ 2 = N := Real.sq_sqrt hNreal.le
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by dsimp [r]; omega)
  apply real_lag_upper hu_nn (Real.sqrt_nonneg _) hu2 hr_pos hr_gt hr_le
  rwa [hsqN]

theorem upper (N : ℕ) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 N) : ℝ) ≤
      (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  dsimp [Finset.maxSidonSubsetCard]
  exact (Nat.cast_le (α := ℝ).mpr (Finset.sup_le fun B hB => by
    rw [mem_filter, mem_powerset] at hB
    exact Nat.le_floor (sidon_lindstrom N B hB.1 hB.2))).trans (Nat.floor_le (by positivity))

theorem square_upper (n : ℕ) :
    (Finset.maxSidonSubsetCard (Finset.Icc 1 (n^2)) : ℝ) ≤
      (n : ℝ) + Real.sqrt (n : ℝ) + 1 := by
  have h := upper (n^2)
  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)] at h
  have quarter : ((n : ℝ)^2) ^ (4⁻¹ : ℝ) = Real.sqrt (n : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2,
      ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rwa [quarter] at h

end W91.CanonicalLindstrom
