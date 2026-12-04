import CyclicCropVariance
import WindowOscillation
import Mathlib.Tactic

/-! A uniform lower bound on the occupancy of every long cyclic Sidon window. -/

namespace W38.CyclicCropVariance

variable {M : ℕ} [NeZero M]

def count (S : Finset (ZMod M)) (a : ℕ) (t : ZMod M) : ℕ :=
  ((Finset.range a).filter (fun (i : ℕ) => t + (i : ZMod M) ∈ S)).card

/-- A long interval contains d shorter windows, each with at most as many
marks. A deficit in all of them is bounded by the whole-period variance. -/
theorem all_parent_crop_bound (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (a d : ℕ) (ha : 0 < a) (hd : 0 < d) (hfit : a+(d-1) ≤ M) (t : ZMod M) :
    let μ : ℝ := (S.card : ℝ)*a/M
    (d : ℝ) * (max (μ-count S (a+(d-1)) t) 0)^2 ≤
      ((S.card*a+a*(a-1) : ℕ) : ℝ) - M*μ^2 := by
  classical
  let μ : ℝ := (S.card : ℝ)*a/M
  let W (z : ZMod M) : ℝ := count S a z
  let Y : ℝ := count S (a+(d-1)) t
  let D := (Finset.range d).image (fun j : ℕ => t + (j : ZMod M))
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hmean : (∑ z : ZMod M, W z) = (S.card : ℝ)*a := by
    apply Complex.ofReal_injective
    simpa only [W, count, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      AddChar.zero_apply, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.card_range] using
      W38.WindowOscillation.shifted_window_count_character_sum (0 : AddChar (ZMod M) ℂ)
        S (Finset.range a) (fun i : ℕ => (i : ZMod M))
  have hmass : μ*(M : ℝ) = (S.card : ℝ)*a := by dsimp [μ]; field_simp
  have hsq : (∑ z : ZMod M, (W z)^2) ≤ ((S.card*a+a*(a-1) : ℕ) : ℝ) := by
    dsimp only [W, count]
    exact_mod_cast cyclic_window_second_moment S hs a (by omega)
  have hvariance : ∑ z : ZMod M, (W z-μ)^2 =
      (∑ z : ZMod M, (W z)^2) - (M : ℝ)*μ^2 := by
    have ex (z : ZMod M) : (W z-μ)^2 = (W z)^2-2*μ*W z+μ^2 := by ring
    simp only [ex, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hmean]
    rw [← hmass]
    ring
  have hdc : D.card = d := by
    have hinj : Set.InjOn (fun j : ℕ => t + (j : ZMod M)) (Finset.range d : Set ℕ) := by
      intro i hi j hj he
      have hcast := congrArg ZMod.val (add_left_cancel he)
      have hiM : i < M := by have := Finset.mem_range.mp hi; omega
      have hjM : j < M := by have := Finset.mem_range.mp hj; omega
      simpa only [ZMod.val_natCast_of_lt hiM, ZMod.val_natCast_of_lt hjM] using hcast
    exact (Finset.card_image_of_injOn hinj).trans (Finset.card_range d)
  have hsub (z : ZMod M) (hz : z ∈ D) : W z ≤ Y := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hjd := Finset.mem_range.mp hj
    change ((count S a (t+j) : ℕ) : ℝ) ≤ (count S (a+(d-1)) t : ℝ)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn (fun i : ℕ => j+i)
    · intro i hi
      obtain ⟨hir,hiS⟩ := Finset.mem_filter.mp (show i ∈ _ from hi)
      have hia := Finset.mem_range.mp hir
      have hindex : j+i < a+(d-1) := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hindex,
        by simpa only [Nat.cast_add, add_assoc] using hiS⟩
    · exact (fun _ _ _ _ he => Nat.add_left_cancel he)
  change (d : ℝ)*(max (μ-Y) 0)^2 ≤ _
  calc
    _ = ∑ _z ∈ D, (max (μ-Y) 0)^2 := by simp only [Finset.sum_const, hdc, nsmul_eq_mul]
    _ ≤ ∑ z ∈ D, (W z-μ)^2 := by
      apply Finset.sum_le_sum
      intro z hz
      have h := hsub z hz
      by_cases hlow : 0 ≤ μ-Y
      · rw [max_eq_left hlow]
        have hsquare := (sq_le_sq₀ hlow (show 0 ≤ μ-W z by linarith)).mpr
          (show μ-Y ≤ μ-W z by linarith)
        nlinarith only [hsquare]
      · rw [max_eq_right (by linarith), zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
    _ ≤ ∑ z : ZMod M, (W z-μ)^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ D) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by rw [hvariance]; exact sub_le_sub_right hsq _

/-- A half-density arc at this scale cannot occur in any modular Sidon
parent of at least square-root size. -/
theorem more_than_half_density (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (s : ℕ) (hs0 : 0 < s) (hsize : M ≤ S.card^2)
    (hthreshold : 3*S.card ≤ s^2) (hfit : 4*s*S.card ≤ M) (t : ZMod M) :
    2*s < count S (4*s*S.card) t := by
  let b := S.card
  let a := 3*s*b
  let d := s*b+1
  let μ : ℝ := (b : ℝ)*a/M
  let Y := count S (4*s*b) t
  have hMpos := NeZero.pos M
  have hbpos : 0 < b := by
    by_contra! h
    have he : S.card = 0 := by change b = 0; omega
    simp only [he, zero_pow (by decide : 2 ≠ 0)] at hsize
    omega
  have hap : 0 < a := by dsimp [a]; positivity
  have hdp : 0 < d := by dsimp [d]; omega
  have hlen : a+(d-1) = 4*s*b := by dsimp [a,d]; rw [Nat.add_sub_cancel]; ring
  have hh := all_parent_crop_bound S hs a d hap hdp (by rw [hlen]; exact hfit) t
  dsimp only at hh
  rw [hlen] at hh
  change (d : ℝ)*(max (μ-Y) 0)^2 ≤ ((b*a+a*(a-1) : ℕ) : ℝ)-(M : ℝ)*μ^2 at hh
  have hmR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hsizeR : (M : ℝ) ≤ (b : ℝ)^2 := by exact_mod_cast hsize
  have hm : (M : ℝ)*μ = (b : ℝ)*a := by dsimp only [μ]; field_simp
  have hmu : 3*(s : ℝ) ≤ μ := by
    apply (le_div_iff₀ hmR).mpr
    calc
      _ ≤ (3*(s : ℝ))*(b : ℝ)^2 := mul_le_mul_of_nonneg_left hsizeR (by positivity)
      _ = _ := by dsimp [a]; push_cast; ring
  have hv : (a : ℝ)^2 ≤ (M : ℝ)*μ^2 := by
    apply (le_of_mul_le_mul_left _ hmR)
    calc
      _ ≤ (b : ℝ)^2*(a : ℝ)^2 := mul_le_mul_of_nonneg_right hsizeR (sq_nonneg _)
      _ = ((M : ℝ)*μ)^2 := by rw [hm]; ring
      _ = _ := by ring
  have haa : ((a-1 : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a 1
  have hcap : (d : ℝ)*(max (μ-Y) 0)^2 ≤ (b : ℝ)*a := by
    simp only [Nat.cast_add, Nat.cast_mul] at hh
    nlinarith only [hh,hv,mul_le_mul_of_nonneg_left haa (Nat.cast_nonneg a)]
  by_contra! hbad
  have hY : (Y : ℝ) ≤ 2*(s : ℝ) := by exact_mod_cast hbad
  have hroot : (s : ℝ) ≤ max (μ-Y) 0 := le_trans (by linarith only [hmu,hY]) (le_max_left _ _)
  have hsq : (s : ℝ)^2 ≤ (max (μ-Y) 0)^2 :=
    (sq_le_sq₀ (Nat.cast_nonneg s) (le_max_right _ _)).mpr hroot
  have hlow := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg d)).trans hcap
  have h3 : (3 : ℝ)*b ≤ (s : ℝ)^2 := by exact_mod_cast hthreshold
  have hmul := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (s : ℝ)*b by positivity)
  have hsp : (0 : ℝ) < s := by exact_mod_cast hs0
  dsimp only [a,d] at hlow
  push_cast at hlow
  nlinarith only [hlow,hmul,sq_pos_of_pos hsp]

end W38.CyclicCropVariance
