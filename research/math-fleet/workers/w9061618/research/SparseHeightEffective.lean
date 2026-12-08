import SparseHeightDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace DenseSidon.MixedRadix.HeightTags

open ActualVolume (labels volume labels_le_square supply_height volume_bounds volume_floor mass mass_pos)
open Critical (rate rate_bounds)
open LogCritical (width width_small width_cap)

theorem capacity_window {N s : Nat} (hn : capacity s ≤ N) :
    ∃ k, s ≤ k ∧ capacity k ≤ N ∧ N < capacity (k+1) := by
  have loop (m : Nat) : ∃ k, s ≤ k ∧ capacity k ≤ capacity s + m ∧
      capacity s + m < capacity (k+1) := by
    induction m with
    | zero => exact ⟨s,Nat.le_refl _,Nat.le_refl _,capacity_rises s⟩
    | succ m ih =>
      obtain ⟨k,hk,hlo,hhi⟩ := ih
      by_cases h : capacity s + (m+1) < capacity (k+1)
      · exact ⟨k,hk,by omega,h⟩
      · have q := capacity_rises (k+1)
        exact ⟨k+1,by omega,by omega,by omega⟩
  have id : capacity s + (N-capacity s) = N := by omega
  simpa [id] using loop (N-capacity s)


theorem effective_binary_ceiling {k N e : ℕ} (hk : 100000 ≤ k)
    (lo : capacity k ≤ N) (hi : N ≤ 2^e) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      (2:ℝ)^(8*(width k:ℝ)+rate*((e:ℝ)-(volume k:ℝ))+3) := by
  have rc : 0 ≤ rate := by linarith [rate_bounds.1]
  have hN : (N:ℝ) ≤ (2:ℝ)^e := by exact_mod_cast hi
  have supply := supply_height hk
  have two : 2 ≤ labels k := by omega
  have leftPower := Real.rpow_le_rpow (Nat.cast_nonneg N) hN rc
  rw [←Real.rpow_natCast (2:ℝ) e,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at leftPower
  have floor : rate*(volume k:ℝ)-8*(width k:ℝ) < (labels k:ℝ)+1 := Nat.lt_floor_add_one _
  have tcast : ((labels k-2:ℕ):ℝ) = (labels k:ℝ)-2 := by
    simp only [Nat.cast_sub two,Nat.cast_ofNat]
  have cost : (e:ℝ)*rate ≤ ((labels k-2:ℕ):ℝ)+(8*(width k:ℝ)+rate*((e:ℝ)-(volume k:ℝ))+3) := by
    rw [tcast]
    nlinarith only [floor]
  have lower : (2:ℝ)^(labels k-2) ≤ (labels k:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ) := by
    exact_mod_cast logarithmic_stage_count hk lo
  have bound := leftPower.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) cost)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg (by norm_num) _))


theorem effective_stage {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) (hi : N≤capacity (k+1)) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      (2:ℝ)^((8+6*rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3) := by
  have h := effective_binary_ceiling hk lo (hi.trans (next_entropy_ceiling k).le)
  have balance : 8*(width k:ℝ)+rate*((((volume k+3*k+6*((k+1).log2+1)+4):ℕ):ℝ)-(volume k:ℝ))+3 =
      (8+6*rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3 := by
    unfold width
    push_cast
    ring
  rwa [balance] at h

theorem effective_all_cutoffs {N : ℕ} (hn : capacity 100000 ≤ N) :
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      (2:ℝ)^((8+6*rate)*(width N.log2.sqrt:ℝ)+3*rate*(N.log2.sqrt:ℝ)+4*rate+3) := by
  obtain ⟨k,hk,lo,hi⟩ := capacity_window hn
  have npos := (capacity_pos k).trans_le lo
  have power : (2:ℕ)^(k*k) ≤ N := by
    have a := (Nat.pow_le_pow_right (by decide : 0<2) (volume_bounds k).1).trans (volume_floor k).1
    have m : mass k ≤ capacity k := by
      rw [capacity_eq]
      simpa only [Nat.one_mul] using (Nat.mul_le_mul_right (mass k)
        (show 1≤(2:ℕ)^(k+6*countSlots k) from Nat.pow_pos (by decide : 0<2)))
    exact a.trans (m.trans lo)
  have logBound := (Nat.le_log2 npos.ne').mpr power
  have kBound : k ≤ N.log2.sqrt := Nat.le_sqrt.mpr logBound
  have lBound : (labels k:ℝ) ≤ N.log2 := by exact_mod_cast (labels_le_square k).trans logBound
  have kReal : (k:ℝ) ≤ N.log2.sqrt := by exact_mod_cast kBound
  have hp : k+1 ≤ N.log2.sqrt+1 := Nat.add_le_add_right kBound 1
  have lowPower : 2^((k+1).log2) ≤ k+1 := Nat.log2_self_le (Nat.succ_ne_zero k)
  have hl := (Nat.le_log2 (Nat.succ_ne_zero N.log2.sqrt)).mpr (lowPower.trans hp)
  have nw : width k ≤ width N.log2.sqrt := Nat.add_le_add_right hl 1
  have wReal : (width k:ℝ) ≤ width N.log2.sqrt := by exact_mod_cast nw
  have rc : 0≤3*rate := by linarith [rate_bounds.1]
  have wc : 0≤8+6*rate := by linarith [rate_bounds.1]
  have expBound :
      (8+6*rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3 ≤
      (8+6*rate)*(width N.log2.sqrt:ℝ)+3*rate*(N.log2.sqrt:ℝ)+4*rate+3 := by
    linarith only [mul_le_mul_of_nonneg_left kReal rc,mul_le_mul_of_nonneg_left wReal wc]
  apply (effective_stage hk lo hi.le).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) expBound)
    (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem marker_polynomial (k : ℕ) :
    (2:ℝ)^((8+6*rate)*(width k:ℝ)) ≤ (2*((k:ℝ)+1))^11 := by
  have h := Nat.log2_self_le (Nat.succ_ne_zero k)
  have step : (2:ℕ)^(width k) ≤ 2*(k+1) := by
    rw [width,Nat.pow_succ,Nat.mul_comm 2 (k+1)]
    exact Nat.mul_le_mul_right 2 h
  have eleven : 8+6*rate≤11 := by linarith [rate_bounds.2]
  have cap : (2:ℕ)^(11*width k) ≤ (2*(k+1))^11 := by
    rw [Nat.mul_comm 11 (width k),Nat.pow_mul]
    exact Nat.pow_le_pow_left step 11
  calc
    (2:ℝ)^((8+6*rate)*(width k:ℝ)) ≤ (2:ℝ)^(11*(width k:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right eleven (Nat.cast_nonneg _))
    _ = (2:ℝ)^((11*width k:ℕ):ℝ) := by rw [Nat.cast_mul,Nat.cast_ofNat]
    _ = (2:ℝ)^(11*width k) := Real.rpow_natCast _ _
    _ ≤ (2*((k:ℝ)+1))^11 := by exact_mod_cast cap

theorem polynomial_loss {N : ℕ} (hn : capacity 100000 ≤ N) :
    let R := N.log2.sqrt
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ taggedSet).ncard:ℝ)) *
      ((2*((R:ℝ)+1))^11 * (2:ℝ)^(3*rate*(R:ℝ)+4*rate+3)) := by
  let R := N.log2.sqrt
  have bound := effective_all_cutoffs hn
  have split : (8+6*rate)*(width R:ℝ)+3*rate*(R:ℝ)+4*rate+3 =
      (8+6*rate)*(width R:ℝ)+(3*rate*(R:ℝ)+4*rate+3) := by ring
  rw [split,Real.rpow_add (by norm_num : (0:ℝ)<2)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (marker_polynomial R) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem taggedSet_infinite : taggedSet.Infinite := by
  intro finite
  let k := max 100000 (taggedSet.ncard+2)
  have huge : 100000≤k := le_max_left _ _
  have count : taggedSet.ncard+2≤k := le_max_right _ _
  have lower := logarithmic_stage_count (N:=capacity k) huge le_rfl
  have cap := Set.ncard_le_ncard (s:=Set.Icc 1 (capacity k) ∩ taggedSet)
    Set.inter_subset_right finite
  let L := labels k
  have contrary : 2^(L-2) ≤ L*taggedSet.ncard :=
    lower.trans (Nat.mul_le_mul_left _ cap)
  have large : 10*k+70010 ≤ L := supply_height huge
  have a : L ≤ 2^(2*width k) := by
    have step := Nat.mul_le_mul ((Nat.le_succ k).trans (width_cap k)) ((Nat.le_succ k).trans (width_cap k))
    rw [←Nat.pow_add] at step
    exact (labels_le_square k).trans (by simpa only [two_mul] using step)
  have b : taggedSet.ncard ≤ 2^(width k) := (show taggedSet.ncard ≤ k+1 by omega).trans (width_cap k)
  have bound := contrary.trans (Nat.mul_le_mul a b)
  rw [←Nat.pow_add] at bound
  have w := width_small k
  have exp : 2*width k+width k < L-2 := by omega
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide : 1<2) exp)


/-- The same infinite Sidon set satisfies the explicit estimate on every cutoff. -/
theorem explicit_quantitative_sidon : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ, stageCutoff 100000 ≤ N →
      (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
        ((2*((N.log2.sqrt:ℝ)+1))^11 * (2:ℝ)^(3*rate*(N.log2.sqrt:ℝ)+4*rate+3)) := by
  have count := countSlots_le 100000
  have ten : (100000:ℕ).log2+1=17 := by decide
  have small : 100000+6*countSlots 100000≤2*100000 := by omega
  have bound : capacity 100000≤ActualVolume.cutoff 100000 := by
    rw [capacity_eq,ActualVolume.cutoff]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small)
  exact ⟨taggedSet,taggedSet_infinite,taggedSet_sidon,fun _ h =>
    polynomial_loss (bound.trans ((ActualVolume.cutoff_upper _).trans h))⟩

end DenseSidon.MixedRadix.HeightTags

#print axioms DenseSidon.MixedRadix.HeightTags.effective_all_cutoffs
#print axioms DenseSidon.MixedRadix.HeightTags.explicit_quantitative_sidon
