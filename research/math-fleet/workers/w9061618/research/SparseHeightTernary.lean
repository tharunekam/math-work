import SparseHeightEffective

namespace DenseSidon.MixedRadix.HeightTags

open ActualVolume (labels labels_le_square volume volume_bounds volume_floor mass)
open Critical (rate rate_bounds)
open LogCritical (width)

private theorem ternary_rate : (27:ℝ)^rate ≤ 4 := by
  calc
    (27:ℝ)^rate ≤ (27:ℝ)^((5:ℝ)/12) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) rate_bounds.2.le
    _ = ((27:ℝ)^(5:ℕ))^((12:ℝ)⁻¹) := by
      rw [←Real.rpow_natCast 27 5,←Real.rpow_mul (by norm_num : (0:ℝ)≤27)]
      congr 1
      ring
    _ ≤ ((4:ℝ)^(12:ℕ))^((12:ℝ)⁻¹) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 4 := by
      rw [←Real.rpow_natCast 4 12,←Real.rpow_mul (by norm_num : (0:ℝ)≤4)]
      norm_num

private theorem tag_charge (t : ℕ) : ((27:ℝ)^t)^rate ≤ (2:ℝ)^(2*(t:ℝ)) := by
  calc
    ((27:ℝ)^t)^rate = ((27:ℝ)^rate)^t := by
      rw [←Real.rpow_natCast 27 t,←Real.rpow_mul (by norm_num : (0:ℝ)≤27),
        mul_comm (t:ℝ) rate,Real.rpow_mul (by norm_num : (0:ℝ)≤27),Real.rpow_natCast]
    _ ≤ (4:ℝ)^t := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) ternary_rate t
    _ = (2:ℝ)^(2*(t:ℝ)) := by
      rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
      norm_num

theorem ternary_stage {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) (hi : N≤capacity (k+1)) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      (2:ℝ)^(10*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3) := by
  have rc : 0≤rate := by linarith [rate_bounds.1]
  let e:=volume k+3*k+4
  have natcap : N≤2^e*27^(width k) := hi.trans (next_capacity_product k).le
  have cap : (N:ℝ)≤(2:ℝ)^e*(27:ℝ)^(width k) := by exact_mod_cast natcap
  have bound := Real.rpow_le_rpow (Nat.cast_nonneg N) cap rc
  rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast 2 e,
      ←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at bound
  have charge := mul_le_mul_of_nonneg_left (tag_charge (width k))
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) ((e:ℝ)*rate))
  rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)] at charge
  have orig := logarithmic_stage_count hk lo
  have low : (2:ℝ)^(labels k-2) ≤ (labels k:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ) := by
    exact_mod_cast orig
  have floor : rate*(volume k:ℝ)-8*(width k:ℝ) < (labels k:ℝ)+1 := Nat.lt_floor_add_one _
  have large := ActualVolume.supply_height hk
  have shift : ((labels k-2:ℕ):ℝ)=(labels k:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤labels k),Nat.cast_ofNat]
  have exponent : (e:ℝ)*rate+2*(width k:ℝ) ≤
      ((labels k-2:ℕ):ℝ)+(10*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3) := by
    rw [shift]
    dsimp [e]
    push_cast
    nlinarith only [floor]
  have upper := (bound.trans charge).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right low (Real.rpow_nonneg (by norm_num) _))

theorem ternary_all_cutoffs {N : ℕ} (hn : capacity 100000 ≤ N) :
    let R := N.log2.sqrt
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      ((2*((R:ℝ)+1))^10 * (2:ℝ)^(3*rate*(R:ℝ)+4*rate+3)) := by
  let R := N.log2.sqrt
  obtain ⟨k,hk,lo,hi⟩ := capacity_window hn
  have npos := (capacity_pos k).trans_le lo
  have power : (2:ℕ)^(k*k) ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0<2) (volume_bounds k).1).trans
      ((volume_floor k).1.trans ((mass_le_capacity k).trans lo))
  have logBound := (Nat.le_log2 npos.ne').mpr power
  have kBound : k≤R := Nat.le_sqrt.mpr logBound
  have lBound : (labels k:ℝ)≤N.log2 := by exact_mod_cast (labels_le_square k).trans logBound
  have carry : (2:ℕ)^(width k)≤2*(R+1) := by
    have lower := (Nat.log2_self_le (Nat.succ_ne_zero k)).trans (Nat.add_le_add_right kBound 1)
    rw [width,Nat.pow_succ,Nat.mul_comm 2 (R+1)]
    exact Nat.mul_le_mul_right 2 lower
  have temp : (2:ℝ)^(10*(width k:ℝ)) ≤ (2*((R:ℝ)+1))^10 := by
    have natpower := Nat.pow_le_pow_left carry 10
    rw [←Nat.pow_mul] at natpower
    calc
      (2:ℝ)^(10*(width k:ℝ)) = (2:ℝ)^((width k*10:ℕ):ℝ) := by
        congr 1; push_cast; ring
      _ = (2:ℝ)^(width k*10) := Real.rpow_natCast _ _
      _ ≤ (2*((R:ℝ)+1))^10 := by exact_mod_cast natpower
  have pred : 3*rate*(k:ℝ)+4*rate+3≤3*rate*(R:ℝ)+4*rate+3 := by
    have x : (k:ℝ)≤R := by exact_mod_cast kBound
    linarith only [mul_le_mul_of_nonneg_left x (show 0≤3*rate by linarith [rate_bounds.1])]
  have stage := ternary_stage hk lo hi.le
  rw [show 10*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3=10*(width k:ℝ)+(3*rate*(k:ℝ)+4*rate+3) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)] at stage
  exact stage.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (mul_le_mul temp (Real.rpow_le_rpow_of_exponent_le (by norm_num) pred)
      (Real.rpow_nonneg (by norm_num) _) (by positivity))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem ternary_quantitative_sidon : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ, stageCutoff 100000 ≤ N →
      (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
        ((2*((N.log2.sqrt:ℝ)+1))^10 * (2:ℝ)^(3*rate*(N.log2.sqrt:ℝ)+4*rate+3)) := by
  have count := countSlots_le 100000
  have ten : (100000:ℕ).log2+1=17 := by decide
  have small : 100000+6*countSlots 100000≤2*100000 := by omega
  have bound : capacity 100000≤ActualVolume.cutoff 100000 := by
    apply (capacity_upper _).trans
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)
  exact ⟨taggedSet,taggedSet_infinite,taggedSet_sidon,fun _ h =>
    ternary_all_cutoffs (bound.trans ((ActualVolume.cutoff_upper _).trans h))⟩

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.ternary_stage
#print axioms DenseSidon.MixedRadix.HeightTags.ternary_quantitative_sidon
