import ActualModulusBudget

namespace DenseSidon.MixedRadix.ActualVolume

open Critical (rate rate_bounds)
open LogCritical (width width_small width_gap width_cap)

theorem at_least_square_labels (k : ℕ) : LogCritical.labels k ≤ labels k := by
  apply Nat.floor_le_floor
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left (volume_real k) (by linarith [rate_bounds.1])) _

private theorem long_label {k : ℕ} (hk : 32 ≤ k) : 2*k+2 ≤ labels k := by
  unfold labels
  apply Nat.le_floor
  have k32 : (32:ℝ) ≤ k := by exact_mod_cast hk
  have kz : (0:ℝ) ≤ k := by positivity
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have g := mul_le_mul_of_nonneg_left (volume_real k) (show 0≤rate by linarith [rate_bounds.1])
  have h := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ))
  have t := mul_nonneg (show 0≤(k:ℝ)-32 by linarith) kz
  push_cast
  nlinarith only [w,g,h,t,k32]

theorem labels_le_square (k : ℕ) : labels k ≤ k*k := by
  rcases k with _ | n
  · norm_num [labels,volume,mass,moduli,LogCritical.width]
  apply Nat.floor_le_of_le
  have k1 : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hi : (volume (n+1):ℝ) ≤ ((n+1:ℕ):ℝ)^2+(n+1:ℕ) := by
    rw [pow_two]
    exact_mod_cast (volume_bounds (n+1)).2
  have m := mul_le_mul_of_nonneg_left hi (show 0≤rate by linarith [rate_bounds.1])
  have t := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2])
    (show 0≤((n+1:ℕ):ℝ)^2+(n+1:ℕ) by positivity)
  have h := mul_nonneg (show 0≤((n+1:ℕ):ℝ)-1 by linarith)
    (show (0:ℝ)≤(n+1:ℕ) by positivity)
  push_cast at *
  nlinarith only [m,t,h,show (0:ℝ)≤width (n+1) by positivity]

private theorem exists_height (p : ℕ) : ∃ k, p ≤ 2^(labels k) := by
  let k := max 32 (p.log2+1)
  have h := long_label (k:=k) (le_max_left _ _)
  have l : p.log2+1 ≤ k := le_max_right _ _
  exact ⟨k,(Nat.le_of_lt Nat.lt_log2_self).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

noncomputable def height (p : ℕ) : ℕ := Nat.find (exists_height p)

theorem height_cap (p : ℕ) : p ≤ 2^(labels (height p)) := Nat.find_spec (exists_height p)

theorem height_le {p k : ℕ} (bound : p ≤ 2^(labels k)) : height p ≤ k :=
  Nat.find_min' (exists_height p) bound

theorem before_height {p j : ℕ} (hj : j < height p) : 2^(labels j) < p := by
  by_contra! bad
  have h := height_le bad
  omega

set_option exponentiation.threshold 70000 in
theorem height_large {p : ℕ} (hp : 2^70000 ≤ p) : 256 ≤ height p := by
  by_contra! bad
  have cap := height_cap p
  have sq := Nat.mul_le_mul (show height p ≤ 255 by omega) (show height p ≤ 255 by omega)
  have hn := labels_le_square (height p)
  have small := Nat.pow_lt_pow_right (by decide : 1<2) (show labels (height p)<70000 by omega)
  exact (Nat.not_lt_of_ge (hp.trans cap)) small

theorem previous_cap {p : ℕ} (hp : 2^70000 ≤ p) : 2^(labels (height p-1)) ≤ p := by
  have h := height_large hp
  exact (before_height (p:=p) (j:=height p-1) (by omega)).le

set_option exponentiation.threshold 70000 in
theorem modulus_lt {p j q : ℕ} (hp : 2^70000 ≤ p) (hj : j < height p)
    (hm : q ≤ 2^(2*j+2)) : q < p := by
  by_cases h : 32 ≤ j
  · exact (hm.trans (Nat.pow_le_pow_right (by decide : 0<2) (long_label h))).trans_lt (before_height hj)
  · exact hm.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2) (show 2*j+2<70000 by omega)).trans_le hp)

/-- The absolute-value cap for every signed witness is strictly below the square
of the lower prime cutoff. Each list entry can consequently account for at most
one distinct eligible prime at the larger height. -/
theorem prime_square_separation {k s A B : ℕ} (hk : 256 ≤ k) (hs : 32 ≤ s)
    (overlap : volume s ≤ labels k+labels s) (ap : A ≤ 2^(labels k)) (bp : B ≤ 2^(labels s)) :
    2*(A*B) < 2^(labels (k-1))*2^(labels (k-1)) := by
  have capR (n : ℕ) (hn : 32 ≤ n) : (labels n:ℝ) ≤ (5/12)*(volume n:ℝ) := by
    have fl : (labels n:ℝ) ≤ rate*(volume n:ℝ)-8*(width n:ℝ) := Nat.floor_le (cap_nonneg hn)
    nlinarith only [fl,mul_nonneg (show 0 ≤ 5/12-rate by linarith [rate_bounds.2])
      (show (0:ℝ)≤volume n by positivity),show (0:ℝ) ≤ width n by positivity]
  have a := capR k (by omega)
  have b := capR s hs
  have ov : (volume s:ℝ) ≤ (labels k:ℝ)+labels s := by exact_mod_cast overlap
  have vmax : (volume k:ℝ) ≤ (k:ℝ)^2+k := by rw [pow_two]; exact_mod_cast (volume_bounds k).2
  have hb : 7*((labels k:ℝ)+labels s) ≤ 5*((k:ℝ)^2+k) := by linarith only [a,b,ov,vmax]
  have k256 : (256:ℝ) ≤ k := by exact_mod_cast hk
  have kz : (0:ℝ) ≤ k := by positivity
  have prev : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by simp only [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  have prevFloor : rate*(volume (k-1):ℝ)-8*(width (k-1):ℝ) < (labels (k-1):ℝ)+1 := Nat.lt_floor_add_one _
  have vprev := volume_real (k-1)
  rw [prev] at vprev
  have x := mul_le_mul_of_nonneg_left vprev (show 0≤rate by linarith [rate_bounds.1])
  have prevW : (width (k-1):ℝ) ≤ k := by
    exact_mod_cast (width_small (k-1)).trans (by omega : k-1+1 ≤ k)
  have lb := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg ((k:ℝ)-1))
  have sq := mul_nonneg (show 0≤(k:ℝ)-256 by linarith) kz
  have exR : 1+((labels k:ℝ)+labels s)<(labels (k-1):ℝ)+labels (k-1) := by
    nlinarith only [hb,prevFloor,x,prevW,lb,sq,k256]
  have ex : 1+(labels k+labels s)<labels (k-1)+labels (k-1) := by exact_mod_cast exR
  have size := Nat.mul_le_mul_left 2 (Nat.mul_le_mul ap bp)
  rw [←Nat.pow_add]
  apply size.trans_lt
  rw [show 2*(2^(labels k)*2^(labels s)) = 2^(1+(labels k+labels s)) by simp [Nat.pow_add]]
  exact Nat.pow_lt_pow_right (by decide : 1<2) ex

/-- At every height at least 64, the label exponent exceeds the deletion exponent
by sixteen times the binary length of k+1. -/
theorem label_deletion_gap {k : ℕ} (hk : 64 ≤ k) :
    labels k = deletions k + 16*width k := by
  have h : (64:ℝ) ≤ k := by exact_mod_cast hk
  have z : (0:ℝ) ≤ k := by positivity
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have base : 0 ≤ rate*(k:ℝ)^2-24*(width k:ℝ) := by
    nlinarith only [w,mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ)),
      mul_nonneg (show 0 ≤ (k:ℝ)-64 by linarith) z,h]
  have nonneg : 0 ≤ rate*(volume k:ℝ)-24*(width k:ℝ) := by
    linarith only [base,mul_le_mul_of_nonneg_left (volume_real k) (show 0≤rate by linarith [rate_bounds.1])]
  unfold labels deletions
  have split : rate*(volume k:ℝ)-8*(width k:ℝ) = (rate*(volume k:ℝ)-24*(width k:ℝ))+((16*width k:ℕ):ℝ) := by push_cast; ring
  rw [split,Nat.floor_add_natCast nonneg (16*width k)]

/-- The complete two-height summation still leaves thirteen binary lengths of exponent
units of prime supply before the logarithmic prime-count denominator. -/
theorem total_height_room {k : ℕ} (hk : 64 ≤ k) :
    (k+1)*(k+1)*2^(2+deletions k) ≤ 2^(labels k-13*width k) := by
  have gap := label_deletion_gap hk
  have large : 1 ≤ (k+1).log2 := (Nat.le_log2 (Nat.succ_ne_zero k)).mpr (by omega)
  have w2 : 2 ≤ width k := by unfold LogCritical.width; omega
  have growth := width_cap k
  have t := Nat.mul_le_mul growth growth
  rw [←Nat.pow_add] at t
  have raised := Nat.mul_le_mul_right (2^(2+deletions k)) t
  rw [←Nat.pow_add] at raised
  exact raised.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))


end DenseSidon.MixedRadix.ActualVolume

#print axioms DenseSidon.MixedRadix.ActualVolume.height_cap
#print axioms DenseSidon.MixedRadix.ActualVolume.prime_square_separation
