import ActualModulusDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace DenseSidon.MixedRadix.ActualVolume

open Critical (rate rate_bounds)
open LogCritical (width width_small width_cap)

/-- A binary ceiling for the observed cutoff retains the exact loss inside one
height window. -/
theorem effective_binary_ceiling {k N e : ℕ} (hk : 100000 ≤ k)
    (lo : cutoff k ≤ N) (hi : N ≤ 2^e) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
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
  have lower : (2:ℝ)^(labels k-2) ≤ (labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := by
    exact_mod_cast logarithmic_stage_count hk lo
  have bound := leftPower.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) cost)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg (by norm_num) _))

/-- The endpoint cost uses the actual product for both the label supply and the cutoff. -/
theorem boundary_loss {k : ℕ} (hk : 100000≤k) :
    ((cutoff k:ℕ):ℝ)^rate ≤
      ((labels k:ℝ)*((Set.Icc 1 (cutoff k) ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^(8*(width k:ℝ)+2*rate*(k:ℝ)+rate+3) := by
  have bound := effective_binary_ceiling hk (le_rfl : cutoff k≤cutoff k) (endpoint_exponent k).le
  have cost : 8*(width k:ℝ)+rate*((((volume k+2*k+1):ℕ):ℝ)-(volume k:ℝ))+3 =
      8*(width k:ℝ)+2*rate*(k:ℝ)+rate+3 := by push_cast; ring
  rwa [cost] at bound

theorem effective_stage {k N : ℕ} (hk : 100000≤k)
    (lo : cutoff k≤N) (hi : N≤cutoff (k+1)) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^(8*(width k:ℝ)+4*rate*(k:ℝ)+5*rate+3) := by
  have bound := effective_binary_ceiling hk lo (hi.trans (next_endpoint_exponent k).le)
  have cost : 8*(width k:ℝ)+rate*((((volume k+4*k+5):ℕ):ℝ)-(volume k:ℝ))+3 =
      8*(width k:ℝ)+4*rate*(k:ℝ)+5*rate+3 := by push_cast; ring
  rwa [cost] at bound

/-- An inequality at every cutoff beyond the displayed threshold, with no hidden
multiplicative constant. The logarithm and its square root are integer floors. -/
theorem effective_all_cutoffs {N : ℕ} (hn : cutoff 100000 ≤ N) :
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^(8*(width N.log2.sqrt:ℝ)+4*rate*(N.log2.sqrt:ℝ)+5*rate+3) := by
  obtain ⟨k,hk,lo,hi⟩ := cutoff_window hn
  have npos : 0<N := lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) (mass_pos k)) lo
  have power : (2:ℕ)^(k*k) ≤ N := by
    have a := (Nat.pow_le_pow_right (by decide : 0<2) (volume_bounds k).1).trans (volume_floor k).1
    have m : mass k ≤ cutoff k := by
      simpa only [cutoff,Nat.one_mul] using (Nat.mul_le_mul_right (mass k)
        (show 1≤(2:ℕ)^(2*k) from Nat.pow_pos (by decide : 0<2)))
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
  have coef : 0≤4*rate := by linarith [rate_bounds.1]
  have expBound :
      8*(width k:ℝ)+4*rate*(k:ℝ)+5*rate+3 ≤
      8*(width N.log2.sqrt:ℝ)+4*rate*(N.log2.sqrt:ℝ)+5*rate+3 := by
    linarith only [mul_le_mul_of_nonneg_left kReal coef,wReal]
  apply (effective_stage hk lo hi.le).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) expBound)
    (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private theorem width_power (k : ℕ) :
    (2:ℝ)^(8*(width k:ℝ)) ≤ (2*((k:ℝ)+1))^8 := by
  have h := Nat.log2_self_le (Nat.succ_ne_zero k)
  have step : (2:ℕ)^(width k) ≤ 2*(k+1) := by
    rw [width,Nat.pow_succ,Nat.mul_comm 2 (k+1)]
    exact Nat.mul_le_mul_right 2 h
  have cap : (2:ℕ)^(8*width k) ≤ (2*(k+1))^8 := by
    rw [Nat.mul_comm 8 (width k),Nat.pow_mul]
    exact Nat.pow_le_pow_left step 8
  calc
    (2:ℝ)^(8*(width k:ℝ)) = (2:ℝ)^((8*width k:ℕ):ℝ) := by rw [Nat.cast_mul,Nat.cast_ofNat]
    _ = (2:ℝ)^(8*width k) := Real.rpow_natCast _ _
    _ ≤ (2*((k:ℝ)+1))^8 := by exact_mod_cast cap

/-- In terms of R = floor(sqrt(floor(log₂ N))), the only exponential loss is
2^(4cR+5c+3). All other losses are explicit polynomial factors. -/
theorem polynomial_loss {N : ℕ} (hn : cutoff 100000 ≤ N) :
    let R := N.log2.sqrt
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      ((2*((R:ℝ)+1))^8 * (2:ℝ)^(4*rate*(R:ℝ)+5*rate+3)) := by
  let R := N.log2.sqrt
  have bound := effective_all_cutoffs hn
  have split : 8*(width R:ℝ)+4*rate*(R:ℝ)+5*rate+3 =
      8*(width R:ℝ)+(4*rate*(R:ℝ)+5*rate+3) := by ring
  rw [split,Real.rpow_add (by norm_num : (0:ℝ)<2)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (width_power R) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

/-- The fixed set is infinite already by the logarithmic prime count at stage
boundaries. -/
theorem sidonSet_infinite : sidonSet.Infinite := by
  intro finite
  let k := max 100000 (sidonSet.ncard+2)
  have huge : 100000≤k := le_max_left _ _
  have count : sidonSet.ncard+2≤k := le_max_right _ _
  have lower := logarithmic_stage_count (N:=cutoff k) huge le_rfl
  have cap := Set.ncard_le_ncard (s:=Set.Icc 1 (cutoff k) ∩ sidonSet)
    Set.inter_subset_right finite
  let L := labels k
  have contrary : 2^(L-2) ≤ L*sidonSet.ncard :=
    lower.trans (Nat.mul_le_mul_left _ cap)
  have large : 10*k+70010 ≤ L := supply_height huge
  have a : L ≤ 2^(2*width k) := by
    have step := Nat.mul_le_mul ((Nat.le_succ k).trans (width_cap k)) ((Nat.le_succ k).trans (width_cap k))
    rw [←Nat.pow_add] at step
    exact (labels_le_square k).trans (by simpa only [two_mul] using step)
  have b : sidonSet.ncard ≤ 2^(width k) := (show sidonSet.ncard ≤ k+1 by omega).trans (width_cap k)
  have bound := contrary.trans (Nat.mul_le_mul a b)
  rw [←Nat.pow_add] at bound
  have w := width_small k
  have exp : 2*width k+width k < L-2 := by omega
  exact (Nat.not_lt_of_ge bound) (Nat.pow_lt_pow_right (by decide : 1<2) exp)

theorem quantitative_sidon : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ, cutoff 100000 ≤ N →
      (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
        (2:ℝ)^(8*(width N.log2.sqrt:ℝ)+4*rate*(N.log2.sqrt:ℝ)+5*rate+3) :=
  ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,fun _ h => effective_all_cutoffs h⟩

theorem explicit_quantitative_sidon : ∃ A : Set ℕ, A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ, stageCutoff 100000 ≤ N →
      (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
        ((2*((N.log2.sqrt:ℝ)+1))^8 * (2:ℝ)^(4*rate*(N.log2.sqrt:ℝ)+5*rate+3)) :=
  ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,fun _ h => polynomial_loss ((cutoff_upper _).trans h)⟩

end DenseSidon.MixedRadix.ActualVolume

#print axioms DenseSidon.MixedRadix.ActualVolume.effective_stage
#print axioms DenseSidon.MixedRadix.ActualVolume.effective_all_cutoffs

#print axioms DenseSidon.MixedRadix.ActualVolume.quantitative_sidon

#print axioms DenseSidon.MixedRadix.ActualVolume.polynomial_loss

#print axioms DenseSidon.MixedRadix.ActualVolume.boundary_loss

#print axioms DenseSidon.MixedRadix.ActualVolume.explicit_quantitative_sidon
