import LogCriticalBudget

namespace DenseSidon.MixedRadix.OneWidth

open Critical (rate rate_bounds loss_transfer)
open LogCritical (width width_small width_cap)

/-- Both the original prime schedule and the one-prime-per-octave schedule
satisfy these relaxed volume bounds at every positive height. -/
structure Geometry (V : ℕ → ℕ) : Prop where
  lower : ∀ k, k*k ≤ 2*V k
  upper : ∀ k, V k ≤ k*k+k

noncomputable def labels (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ⌊rate * (V k:ℝ) - (width k:ℝ)⌋₊

noncomputable def deletions (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ⌊rate * (V k:ℝ) - 5*(width k:ℝ) - 6⌋₊

private theorem near_width {k s : ℕ} (le : k ≤ 4*s) : width k ≤ width s + 2 := by
  have small : s+1 < 2^(width s) := Nat.lt_log2_self
  have bound : k+1 < 2^(width s+2) := by
    rw [Nat.pow_add]
    change k + 1 < 2 ^ width s * 4
    omega
  change (k + 1).log2 + 1 ≤ width s + 2
  exact (Nat.log2_lt (show k + 1 ≠ 0 by omega)).mpr bound

private theorem width_nine {k : ℕ} (hk : 256 ≤ k) : 9 ≤ width k := by
  have h : 8 ≤ (k+1).log2 := (Nat.le_log2 (Nat.succ_ne_zero k)).mpr (by norm_num; omega)
  unfold width
  omega

private theorem nonnegative {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    0 ≤ rate * (V k:ℝ) - 5*(width k:ℝ) - 6 := by
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have kc : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have vol : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
  have widthBound : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have coeff := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg (V k): (0:ℝ)≤_)
  nlinarith only [coeff,vol,widthBound,kr,mul_nonneg (sub_nonneg.mpr kr) kc]

private theorem upper_label {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    (labels V k:ℝ) ≤ rate * (V k:ℝ) - (width k:ℝ) :=
  Nat.floor_le (by linarith only [nonnegative g hk,show (0:ℝ)≤width k by positivity])

/-- The exact integer cap for every contributing height pair loses one
binary length from the prime label. Near heights share the logarithmic loss;
far heights have spare quadratic volume. -/
theorem collision_exponent {V : ℕ → ℕ} (g : Geometry V) {k s : ℕ}
    (hk : 256 ≤ k) (hs : 256 ≤ s) (overlap : V s ≤ labels V k + labels V s) :
    2*(labels V k + labels V s) ≤ V k + deletions V k := by
  have high := upper_label g hk
  have low := upper_label g hs
  have ov : (V s:ℝ) ≤ (labels V k:ℝ) + labels V s := by exact_mod_cast overlap
  have floorBound : rate*(V k:ℝ)-5*(width k:ℝ)-6 < (deletions V k:ℝ)+1 := Nat.lt_floor_add_one _
  have result : 2*((labels V k:ℝ)+labels V s) < (V k:ℝ)+deletions V k+1 := by
    by_cases near : k ≤ 4*s
    · have comparable : (width k:ℝ) ≤ (width s:ℝ)+2 := by exact_mod_cast near_width near
      have large : (9:ℝ) ≤ width k := by exact_mod_cast width_nine hk
      have gain := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
        (show (0:ℝ)≤(width k:ℝ)+width s by positivity)
      nlinarith only [loss_transfer high low ov,comparable,large,gain,floorBound]
    · have gap : 4*(s:ℝ) ≤ k := by exact_mod_cast (show 4*s ≤ k by omega)
      have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
      have vl : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
      have vs : (V s:ℝ) ≤ (s:ℝ)*(s:ℝ)+s := by exact_mod_cast g.upper s
      have widthBound : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
      have vk := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg (V k): (0:ℝ)≤_)
      have ck := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2]) (Nat.cast_nonneg (V k): (0:ℝ)≤_)
      have cs := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2]) (Nat.cast_nonneg (V s): (0:ℝ)≤_)
      have sq := mul_nonneg (sub_nonneg.mpr gap) (show 0≤(k:ℝ)+4*s by positivity)
      have tall := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
      nlinarith only [floorBound,high,low,vl,vs,gap,kr,widthBound,vk,ck,cs,sq,tall,
        show (0:ℝ)≤width k by positivity,show (0:ℝ)≤width s by positivity]
  have n : 2*(labels V k+labels V s) < V k+deletions V k+1 := by exact_mod_cast result
  omega

theorem label_gap {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    labels V k = deletions V k + (4*width k+6) := by
  unfold labels deletions
  have split : rate*(V k:ℝ)-(width k:ℝ) =
      (rate*(V k:ℝ)-5*(width k:ℝ)-6) + ((4*width k+6:ℕ):ℝ) := by push_cast; ring
  rw [split,Nat.floor_add_natCast (nonnegative g hk) (4*width k+6)]

theorem twice_labels_le {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    2 * labels V k ≤ V k := by
  have h := upper_label g hk
  have cost := mul_nonneg (show 0 ≤ 1/2-rate by linarith [rate_bounds.2]) (Nat.cast_nonneg (V k) : (0:ℝ)≤_)
  have z : 2*(labels V k:ℝ) ≤ (V k:ℝ) := by
    nlinarith only [h,cost,show (0:ℝ)≤width k by positivity]
  exact_mod_cast z

theorem label_square {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    labels V k ≤ k*k := by
  have one := Nat.mul_le_mul_left k (show 1≤k by omega)
  rw [Nat.mul_one] at one
  have h := twice_labels_le g hk
  have cap := g.upper k
  omega

/-- The two-height signed witness lies below the product of two admissible
large-height labels. Each nonzero witness can have at most one prime owner. -/
theorem owner_separation {V : ℕ → ℕ} (g : Geometry V) {k s : ℕ} (hk : 257 ≤ k) (hs : 256 ≤ s)
    (step : V k ≤ V (k-1) + 2*k + 2) (overlap : V s ≤ labels V k + labels V s) :
    1 + (labels V k + labels V s) < 2 * labels V (k-1) := by
  have cap (n : ℕ) (hn : 256≤n) : (labels V n:ℝ) ≤ (5/12)*(V n:ℝ) := by
    have h := upper_label g hn
    have cost := mul_nonneg (show 0 ≤ 5/12-rate by linarith [rate_bounds.2])
      (Nat.cast_nonneg (V n) : (0:ℝ)≤_)
    nlinarith only [h,cost,show (0:ℝ)≤width n by positivity]
  have ov : (V s:ℝ) ≤ (labels V k:ℝ)+labels V s := by exact_mod_cast overlap
  have upper : 7*((labels V k:ℝ)+labels V s) ≤ 5*(V k:ℝ) := by
    linarith only [cap k (by omega),cap s hs,ov]
  have prev : rate*(V (k-1):ℝ)-(width (k-1):ℝ) < (labels V (k-1):ℝ)+1 := Nat.lt_floor_add_one _
  have wprev : (width (k-1):ℝ) ≤ (k:ℝ) := by
    exact_mod_cast (width_small (k-1)).trans (by omega : k-1+1≤k)
  have delta : (V k:ℝ) ≤ (V (k-1):ℝ) + 2*(k:ℝ) + 2 := by exact_mod_cast step
  have coeff := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg (V (k-1)) : (0:ℝ)≤_)
  have kr : (257:ℝ) ≤ k := by exact_mod_cast hk
  have growth : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
  have large := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  have result : 1+((labels V k:ℝ)+labels V s) < 2*(labels V (k-1):ℝ) := by
    nlinarith only [upper,prev,wprev,delta,coeff,kr,growth,large]
  exact_mod_cast result

/-- Once height 256 is reached, the lower quadratic volume growth pays for
the entire possible width jump and still gains at least 96 deletion bits. -/
theorem deletion_jump {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k)
    (rise : V k+k ≤ V (k+1)) : deletions V k + 96 ≤ deletions V (k+1) := by
  unfold deletions
  rw [← Nat.floor_add_natCast (nonnegative g hk) 96]
  apply Nat.floor_le_floor
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have step : (V k:ℝ)+(k:ℝ) ≤ (V (k+1):ℝ) := by exact_mod_cast rise
  have w : (width (k+1):ℝ) ≤ (width k:ℝ)+1 := by exact_mod_cast LogCritical.width_step k
  have change := mul_le_mul_of_nonneg_left step (show 0≤rate by linarith [rate_bounds.1])
  have cost := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg k : (0:ℝ)≤_)
  have distributed : rate*(V k:ℝ)+rate*(k:ℝ) ≤ rate*(V (k+1):ℝ) := by
    simpa only [mul_add] using change
  have gain : (101:ℝ) ≤ rate*(k:ℝ) := by nlinarith only [cost,kr]
  have costWidth : 5*(width (k+1):ℝ) ≤ 5*(width k:ℝ)+5 := by linarith only [w]
  norm_num only [Nat.cast_ofNat]
  linarith only [distributed,gain,costWidth]

theorem deletion_step {V : ℕ → ℕ} {k : ℕ} (hk : 256 ≤ k)
    (rise : V k+k ≤ V (k+1)) : deletions V k ≤ deletions V (k+1) := by
  apply Nat.floor_le_floor
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have step : (V k:ℝ)+(k:ℝ) ≤ (V (k+1):ℝ) := by exact_mod_cast rise
  have w : (width (k+1):ℝ) ≤ (width k:ℝ)+1 := by exact_mod_cast LogCritical.width_step k
  have change := mul_le_mul_of_nonneg_left step (show 0≤rate by linarith [rate_bounds.1])
  have cost := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (Nat.cast_nonneg k : (0:ℝ)≤_)
  nlinarith only [change,cost,kr,w]

/-- Charge every pair of heights, the signed quotient-list factor four,
and the full logarithmic denominator from prime counting. Four bits remain. -/
theorem supply_room {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    16*(labels V k * ((k+1)*(k+1)*2^(2+deletions V k))) ≤ 2^(labels V k) := by
  have cap := width_cap k
  have kc := (Nat.le_succ k).trans cap
  have label := (label_square g hk).trans (Nat.mul_le_mul kc kc)
  have rows := Nat.mul_le_mul cap cap
  have prod := Nat.mul_le_mul label (Nat.mul_le_mul_right (2^(2+deletions V k)) rows)
  apply (Nat.mul_le_mul_left 16 prod).trans
  rw [label_gap g hk]
  rw [show deletions V k+(4*width k+6)=4+(width k+width k)+((width k+width k)+(2+deletions V k)) by omega]
  apply le_of_eq
  simp only [Nat.pow_add]
  ring

end DenseSidon.MixedRadix.OneWidth

#print axioms DenseSidon.MixedRadix.OneWidth.collision_exponent
#print axioms DenseSidon.MixedRadix.OneWidth.label_gap
#print axioms DenseSidon.MixedRadix.OneWidth.supply_room

#print axioms DenseSidon.MixedRadix.OneWidth.owner_separation
#print axioms DenseSidon.MixedRadix.OneWidth.deletion_step

#print axioms DenseSidon.MixedRadix.OneWidth.deletion_jump
