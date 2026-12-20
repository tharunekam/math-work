import OneWidthDeletion

namespace DenseSidon.MixedRadix.FractionalWidth

open Critical (rate rate_bounds loss_transfer)
open LogCritical (width width_small width_cap)
open OneWidth (Geometry)

/-- The fractional binary-length cost used in the prime-label ceiling. -/
def discount (k : ℕ) : ℕ := (10*width k+28)/29+2

noncomputable def labels (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ⌊rate*(V k:ℝ)-(discount k:ℝ)⌋₊

noncomputable def deletions (V : ℕ → ℕ) (k : ℕ) : ℕ :=
  ⌊rate*(V k:ℝ)-(discount k:ℝ)-2*(width k:ℝ)-7⌋₊

private theorem discount_cap (k : ℕ) : discount k ≤ width k+2 := by
  unfold discount
  omega

private theorem discount_step (k : ℕ) : discount (k+1) ≤ discount k+1 := by
  have w := LogCritical.width_step k
  unfold discount
  omega

private theorem near_width {k s : ℕ} (le : k ≤ 4*s) : width k ≤ width s+2 := by
  have small : s+1 < 2^(width s) := Nat.lt_log2_self
  have bound : k+1 < 2^(width s+2) := by
    rw [Nat.pow_add]
    change k+1 < 2^width s * 4
    omega
  change (k+1).log2+1 ≤ width s+2
  exact (Nat.log2_lt (show k+1 ≠ 0 by omega)).mpr bound

/-- Uniform after rounding, including when the two logarithms lie on opposite
sides of a jump. Five and seventeen clear the denominator of 3 + 2/5. -/
theorem near_cost {k s : ℕ} (near : k ≤ 4*s) :
    5*(discount k+2*width k+7) ≤ 17*(discount k+discount s) := by
  have w := near_width near
  unfold discount
  omega

private theorem nonnegative {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k) :
    0 ≤ rate*(V k:ℝ)-(discount k:ℝ)-2*(width k:ℝ)-7 := by
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have vol : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
  have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
  have d : (discount k:ℝ) ≤ (width k:ℝ)+2 := by exact_mod_cast discount_cap k
  have coef := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg (V k) : (0:ℝ)≤_)
  have square := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  nlinarith only [kr,vol,w,d,coef,square]

private theorem upper_label {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k) :
    (labels V k:ℝ) ≤ rate*(V k:ℝ)-(discount k:ℝ) :=
  Nat.floor_le (by linarith only [nonnegative g hk,show (0:ℝ)≤width k by positivity])

theorem label_gap {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k) :
    labels V k = deletions V k + (2*width k+7) := by
  unfold labels deletions
  have split : rate*(V k:ℝ)-(discount k:ℝ) =
      (rate*(V k:ℝ)-(discount k:ℝ)-2*(width k:ℝ)-7) + ((2*width k+7:ℕ):ℝ) := by
    push_cast
    ring
  rw [split,Nat.floor_add_natCast (nonnegative g hk) (2*width k+7)]

/-- The original collision-volume envelope, with the new floor conventions
and the same overlap hypothesis as the unrestricted signed witness list. -/
theorem collision_exponent {V : ℕ → ℕ} (g : Geometry V) {k s : ℕ}
    (hk : 256≤k) (hs : 256≤s) (overlap : V s ≤ labels V k+labels V s) :
    2*(labels V k+labels V s) ≤ V k+deletions V k := by
  have high := upper_label g hk
  have low := upper_label g hs
  have ov : (V s:ℝ) ≤ (labels V k:ℝ)+labels V s := by exact_mod_cast overlap
  have floorBound : rate*(V k:ℝ)-(discount k:ℝ)-2*(width k:ℝ)-7 < (deletions V k:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have result : 2*((labels V k:ℝ)+labels V s) < (V k:ℝ)+deletions V k+1 := by
    by_cases near : k ≤ 4*s
    · have room : 5*((discount k:ℝ)+2*(width k:ℝ)+7) ≤
          17*((discount k:ℝ)+discount s) := by exact_mod_cast near_cost near
      have gain := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
        (show (0:ℝ)≤(discount k:ℝ)+discount s by positivity)
      nlinarith only [loss_transfer high low ov,room,gain,floorBound]
    · have gap : 4*(s:ℝ) ≤ k := by exact_mod_cast (show 4*s≤k by omega)
      have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
      have vl : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
      have vs : (V s:ℝ) ≤ (s:ℝ)*(s:ℝ)+s := by exact_mod_cast g.upper s
      have w : (width k:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast width_small k
      have vk := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
        (Nat.cast_nonneg (V k) : (0:ℝ)≤_)
      have ck := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2])
        (Nat.cast_nonneg (V k) : (0:ℝ)≤_)
      have cs := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2])
        (Nat.cast_nonneg (V s) : (0:ℝ)≤_)
      have sq := mul_nonneg (sub_nonneg.mpr gap) (show 0≤(k:ℝ)+4*s by positivity)
      have tall := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
      nlinarith only [floorBound,high,low,vl,vs,gap,kr,w,vk,ck,cs,sq,tall,
        show (0:ℝ)≤discount k by positivity,show (0:ℝ)≤discount s by positivity]
  have n : 2*(labels V k+labels V s) < V k+deletions V k+1 := by exact_mod_cast result
  omega

theorem label_jump {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k)
    (rise : V k+k ≤ V (k+1)) : labels V k+96 ≤ labels V (k+1) := by
  unfold labels
  rw [←Nat.floor_add_natCast (by linarith only [nonnegative g hk,
    show (0:ℝ)≤width k by positivity] : 0≤rate*(V k:ℝ)-(discount k:ℝ)) 96]
  apply Nat.floor_le_floor
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have step : (V k:ℝ)+(k:ℝ) ≤ (V (k+1):ℝ) := by exact_mod_cast rise
  have d : (discount (k+1):ℝ) ≤ (discount k:ℝ)+1 := by exact_mod_cast discount_step k
  have gain := mul_le_mul_of_nonneg_left step (show 0≤rate by linarith [rate_bounds.1])
  have reserve := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg k : (0:ℝ)≤_)
  have distributed : rate*(V k:ℝ)+rate*(k:ℝ) ≤ rate*(V (k+1):ℝ) := by
    simpa only [mul_add] using gain
  have paid : (101:ℝ) ≤ rate*(k:ℝ) := by nlinarith only [reserve,kr]
  norm_num only [Nat.cast_ofNat]
  linarith only [distributed,paid,d]

theorem deletion_jump {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k)
    (rise : V k+k ≤ V (k+1)) : deletions V k+96 ≤ deletions V (k+1) := by
  unfold deletions
  rw [←Nat.floor_add_natCast (nonnegative g hk) 96]
  apply Nat.floor_le_floor
  have kr : (256:ℝ) ≤ k := by exact_mod_cast hk
  have step : (V k:ℝ)+(k:ℝ) ≤ (V (k+1):ℝ) := by exact_mod_cast rise
  have d : (discount (k+1):ℝ) ≤ (discount k:ℝ)+1 := by exact_mod_cast discount_step k
  have w : (width (k+1):ℝ) ≤ (width k:ℝ)+1 := by exact_mod_cast LogCritical.width_step k
  have gain := mul_le_mul_of_nonneg_left step (show 0≤rate by linarith [rate_bounds.1])
  have reserve := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg k : (0:ℝ)≤_)
  have distributed : rate*(V k:ℝ)+rate*(k:ℝ) ≤ rate*(V (k+1):ℝ) := by
    simpa only [mul_add] using gain
  have paid : (101:ℝ) ≤ rate*(k:ℝ) := by nlinarith only [reserve,kr]
  norm_num only [Nat.cast_ofNat]
  linarith only [distributed,paid,d,w]

theorem twice_labels_le {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k) :
    2*labels V k ≤ V k := by
  have cap := upper_label g hk
  have half := mul_nonneg (show 0≤1/2-rate by linarith [rate_bounds.2])
    (Nat.cast_nonneg (V k) : (0:ℝ)≤_)
  have result : 2*(labels V k:ℝ) ≤ (V k:ℝ) := by
    nlinarith only [cap,half,show (0:ℝ)≤discount k by positivity]
  exact_mod_cast result

/-- The bound from the two geometric height sums pays the full logarithmic
prime-count denominator and the factor sixteen of the survivor theorem. -/
theorem supply_room {V : ℕ → ℕ} (g : Geometry V) {k E : ℕ} (hk : 256≤k)
    (budget : E ≤ 5*2^(deletions V k)) : 16*(labels V k*E) ≤ 2^(labels V k) := by
  have one := Nat.mul_le_mul_left k (show 1≤k by omega)
  rw [Nat.mul_one] at one
  have size : labels V k ≤ k*k := by
    have h := twice_labels_le g hk
    have cap := g.upper k
    omega
  have kc := (Nat.le_succ k).trans (width_cap k)
  have sq := Nat.mul_le_mul kc kc
  rw [←Nat.pow_add] at sq
  have l : labels V k ≤ 2^(2*width k) := size.trans (by simpa only [two_mul] using sq)
  calc
    16*(labels V k*E) ≤ 16*(2^(2*width k)*(5*2^(deletions V k))) :=
      Nat.mul_le_mul_left 16 (Nat.mul_le_mul l budget)
    _ = 80*(2^(2*width k)*2^(deletions V k)) := by ring
    _ ≤ 2^7*(2^(2*width k)*2^(deletions V k)) :=
      Nat.mul_le_mul_right _ (by decide : 80≤2^7)
    _ = 2^(labels V k) := by
      rw [label_gap g hk,Nat.pow_add]
      simp only [Nat.pow_add]
      ring

theorem owner_separation {V : ℕ → ℕ} (g : Geometry V) {k s : ℕ} (hk : 257 ≤ k) (hs : 256 ≤ s)
    (step : V k ≤ V (k-1) + 2*k + 2) (overlap : V s ≤ labels V k + labels V s) :
    1 + (labels V k + labels V s) < 2 * labels V (k-1) := by
  have cap (n : ℕ) (hn : 256≤n) : (labels V n:ℝ) ≤ (5/12)*(V n:ℝ) := by
    have h := upper_label g hn
    have cost := mul_nonneg (show 0 ≤ 5/12-rate by linarith [rate_bounds.2])
      (Nat.cast_nonneg (V n) : (0:ℝ)≤_)
    nlinarith only [h,cost,show (0:ℝ)≤discount n by positivity]
  have ov : (V s:ℝ) ≤ (labels V k:ℝ)+labels V s := by exact_mod_cast overlap
  have upper : 7*((labels V k:ℝ)+labels V s) ≤ 5*(V k:ℝ) := by
    linarith only [cap k (by omega),cap s hs,ov]
  have prev : rate*(V (k-1):ℝ)-(discount (k-1):ℝ) < (labels V (k-1):ℝ)+1 := Nat.lt_floor_add_one _
  have wprev : (discount (k-1):ℝ) ≤ (k:ℝ)+2 := by
    have h := discount_cap (k-1)
    have w := width_small (k-1)
    exact_mod_cast (show discount (k-1) ≤ k+2 by omega)
  have delta : (V k:ℝ) ≤ (V (k-1):ℝ) + 2*(k:ℝ) + 2 := by exact_mod_cast step
  have coeff := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg (V (k-1)) : (0:ℝ)≤_)
  have kr : (257:ℝ) ≤ k := by exact_mod_cast hk
  have growth : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
  have large := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  have result : 1+((labels V k:ℝ)+labels V s) < 2*(labels V (k-1):ℝ) := by
    nlinarith only [upper,prev,wprev,delta,coeff,kr,growth,large]
  exact_mod_cast result

/-- The new prime-label exponent gains exactly floor(19 width / 29) minus
two bits at each active height, relative to the one-width construction. -/
theorem extra_label_bits {V : ℕ → ℕ} (g : Geometry V) {k : ℕ} (hk : 256≤k) :
    labels V k = OneWidth.labels V k + (19*width k/29-2) := by
  have wlarge : 4 ≤ width k := by
    have h : 3 ≤ (k+1).log2 := (Nat.le_log2 (Nat.succ_ne_zero k)).mpr (by norm_num; omega)
    unfold width
    omega
  have arith : discount k + (19*width k/29-2) = width k := by
    unfold discount
    omega
  have dr : (discount k:ℝ)+((19*width k/29-2:ℕ):ℝ) = (width k:ℝ) := by
    exact_mod_cast arith
  have valid : 0≤rate*(V k:ℝ)-(width k:ℝ) := by
    have nh := nonnegative g hk
    linarith only [nh,show (0:ℝ)≤discount k by positivity,show (0:ℝ)≤width k by positivity]
  unfold labels OneWidth.labels
  rw [←Nat.floor_add_natCast valid (19*width k/29-2)]
  congr 1
  linarith only [dr]

end DenseSidon.MixedRadix.FractionalWidth

#print axioms DenseSidon.MixedRadix.FractionalWidth.near_cost
#print axioms DenseSidon.MixedRadix.FractionalWidth.label_gap
#print axioms DenseSidon.MixedRadix.FractionalWidth.collision_exponent
#print axioms DenseSidon.MixedRadix.FractionalWidth.label_jump
#print axioms DenseSidon.MixedRadix.FractionalWidth.deletion_jump
#print axioms DenseSidon.MixedRadix.FractionalWidth.twice_labels_le
#print axioms DenseSidon.MixedRadix.FractionalWidth.supply_room
#print axioms DenseSidon.MixedRadix.FractionalWidth.owner_separation
#print axioms DenseSidon.MixedRadix.FractionalWidth.extra_label_bits
