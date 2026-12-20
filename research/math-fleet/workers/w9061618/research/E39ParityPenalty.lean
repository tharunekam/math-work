import E39ConstantPenalty

namespace DenseSidon.MixedRadix.ParityPenalty

open Critical (rate rate_bounds loss_transfer)

/-- Odd labels give one bit of loss for the label cap and seven bits of reserve. -/
noncomputable def labels (V : ℕ → ℕ) (k : ℕ) : ℕ := ⌊rate*(V k : ℝ)-1⌋₊
noncomputable def deletions (V : ℕ → ℕ) (k : ℕ) : ℕ := ⌊rate*(V k : ℝ)-8⌋₊

private theorem nonnegative {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    0 ≤ rate*(V k : ℝ)-8 := by
  have kr : (256 : ℝ) ≤ k := by exact_mod_cast hk
  have size : (k : ℝ)*(k : ℝ) ≤ 2*(V k : ℝ) := by exact_mod_cast g.lower k
  have square := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0 : ℝ) ≤ _)
  have coeff := mul_nonneg (show (0 : ℝ) ≤ rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg (V k) : (0 : ℝ) ≤ _)
  nlinarith only [kr,size,square,coeff]

private theorem upper_label {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    (labels V k : ℝ) ≤ rate*(V k : ℝ)-1 :=
  Nat.floor_le (by linarith only [nonnegative g hk])

theorem label_gap {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    labels V k = deletions V k + 7 := by
  unfold labels deletions
  rw [show rate*(V k : ℝ)-1=(rate*(V k : ℝ)-8)+(7 : ℕ) by push_cast; ring,
    Nat.floor_add_natCast (nonnegative g hk) 7]

theorem collision_exponent {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k s : ℕ}
    (hk : 256 ≤ k) (hs : 256 ≤ s) (overlap : V s+1 ≤ labels V k+labels V s) :
    2*(labels V k+labels V s) ≤ V k+deletions V k := by
  have ov : (V s : ℝ)+1 ≤ (labels V k : ℝ)+labels V s := by exact_mod_cast overlap
  have low : (labels V s : ℝ) ≤ rate*((V s : ℝ)+1)-(1+rate) := by
    calc
      _ ≤ rate*(V s : ℝ)-1 := upper_label g hs
      _ = _ := by ring
  have transfer := loss_transfer (upper_label g hk) low ov
  have floor : rate*(V k : ℝ)-8 < (deletions V k : ℝ)+1 := Nat.lt_floor_add_one _
  have eq : rate^2+2*rate=1 := by
    unfold rate
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have pos : (2/5 : ℝ) ≤ rate := by linarith [rate_bounds.1]
  have r : 2*((labels V k : ℝ)+labels V s) < (V k : ℝ)+(deletions V k : ℝ)+1 := by
    nlinarith only [transfer,floor,eq,pos]
  have t : 2*(labels V k+labels V s)<V k+deletions V k+1 := by exact_mod_cast r
  omega

theorem twice_labels_le {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k : ℕ} (hk : 256 ≤ k) :
    2*labels V k ≤ V k := by
  have upper := upper_label g hk
  have budget := mul_nonneg (show (0 : ℝ) ≤ 1/2-rate by linarith [rate_bounds.2])
    (Nat.cast_nonneg (V k) : (0 : ℝ) ≤ _)
  have r : 2*(labels V k : ℝ) ≤ (V k : ℝ) := by nlinarith only [upper,budget]
  exact_mod_cast r

theorem deletion_jump {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k : ℕ} (hk : 256 ≤ k)
    (rise : V k+k ≤ V (k+1)) : deletions V k + 96 ≤ deletions V (k+1) := by
  unfold deletions
  rw [← Nat.floor_add_natCast (nonnegative g hk) 96]
  apply Nat.floor_le_floor
  have step : (V k : ℝ)+(k : ℝ) ≤ (V (k+1) : ℝ) := by exact_mod_cast rise
  have pos : 0 ≤ rate := by linarith [rate_bounds.1]
  have growth := mul_le_mul_of_nonneg_left step pos
  have coeff := mul_nonneg (show (0 : ℝ) ≤ rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg k : (0 : ℝ) ≤ _)
  have t : (256 : ℝ) ≤ k := by exact_mod_cast hk
  have distributed : rate*(V k:ℝ)+rate*(k:ℝ) ≤ rate*(V (k+1):ℝ) := by
    simpa only [mul_add] using growth
  have gain : (96:ℝ) ≤ rate*(k:ℝ) := by nlinarith only [coeff,t]
  norm_num only [Nat.cast_ofNat]
  linarith only [distributed,gain]

theorem owner_separation {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k s : ℕ} (hk : 257 ≤ k) (hs : 256 ≤ s)
    (step : V k ≤ V (k-1) + 2*k + 2) (overlap : V s ≤ labels V k + labels V s) :
    1 + (labels V k + labels V s) < 2 * labels V (k-1) := by
  have cap (n : ℕ) (hn : 256≤n) : (labels V n:ℝ) ≤ (5/12)*(V n:ℝ) := by
    have h := upper_label g hn
    have cost := mul_nonneg (show 0 ≤ 5/12-rate by linarith [rate_bounds.2])
      (Nat.cast_nonneg (V n) : (0:ℝ)≤_)
    nlinarith only [h,cost]
  have ov : (V s:ℝ) ≤ (labels V k:ℝ)+labels V s := by exact_mod_cast overlap
  have upper : 7*((labels V k:ℝ)+labels V s) ≤ 5*(V k:ℝ) := by
    linarith only [cap k (by omega),cap s hs,ov]
  have prev : rate*(V (k-1):ℝ)-1 < (labels V (k-1):ℝ)+1 := Nat.lt_floor_add_one _
  have delta : (V k:ℝ) ≤ (V (k-1):ℝ) + 2*(k:ℝ) + 2 := by exact_mod_cast step
  have coeff := mul_nonneg (show 0 ≤ rate-2/5 by linarith [rate_bounds.1])
    (Nat.cast_nonneg (V (k-1)) : (0:ℝ)≤_)
  have kr : (257:ℝ) ≤ k := by exact_mod_cast hk
  have growth : (k:ℝ)*(k:ℝ) ≤ 2*(V k:ℝ) := by exact_mod_cast g.lower k
  have large := mul_nonneg (sub_nonneg.mpr kr) (Nat.cast_nonneg k : (0:ℝ)≤_)
  have result : 1+((labels V k:ℝ)+labels V s) < 2*(labels V (k-1):ℝ) := by
    nlinarith only [upper,prev,delta,coeff,kr,growth,large]
  exact_mod_cast result


/-- After the preceding prime-window count, the seven-bit reserve pays
for the sixteenfold prime-supply margin at every active height. -/
theorem prime_supply_room {V : ℕ → ℕ} (g : OneWidth.Geometry V) {k count : ℕ}
    (hk : 256 ≤ k) (charged : labels V k*count ≤ 8*2^(deletions V k)) :
    16*(labels V k*count) ≤ 2^(labels V k) := by
  have headroom : 16*8 ≤ (2 : ℕ)^7 := by decide
  calc
    _ ≤ 16*(8*2^(deletions V k)) := Nat.mul_le_mul_left 16 charged
    _ = (16*8)*2^(deletions V k) := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2^7*2^(deletions V k) := Nat.mul_le_mul_right _ headroom
    _ = 2^(labels V k) := by rw [label_gap g hk,Nat.pow_add,Nat.mul_comm]

end DenseSidon.MixedRadix.ParityPenalty
#print axioms DenseSidon.MixedRadix.ParityPenalty.label_gap
#print axioms DenseSidon.MixedRadix.ParityPenalty.collision_exponent
#print axioms DenseSidon.MixedRadix.ParityPenalty.twice_labels_le
#print axioms DenseSidon.MixedRadix.ParityPenalty.deletion_jump
#print axioms DenseSidon.MixedRadix.ParityPenalty.owner_separation
#print axioms DenseSidon.MixedRadix.ParityPenalty.prime_supply_room
