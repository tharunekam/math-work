import CriticalSidonDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace DenseSidon.MixedRadix.Critical

/-- All losses are explicit, including both the height rounding and the logarithmic
prime-counting denominator. -/
theorem effective_stage {k N : ℕ} (hk : 100000 ≤ k)
    (lo : stageCutoff k ≤ N) (hi : N ≤ stageCutoff (k+1)) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^((8+5*rate)*(k:ℝ)+4*rate+3) := by
  let e := (k+1)*(k+1)+3*(k+1)
  have rc : 0 ≤ rate := by linarith [rate_bounds.1]
  have hN : (N:ℝ) ≤ (2:ℝ)^e := by
    change N ≤ 2^e at hi
    exact_mod_cast hi
  have two : 2 ≤ labels k := by
    apply Nat.le_floor
    have kr : (100000:ℝ) ≤ k := by exact_mod_cast hk
    have kz : (0:ℝ) ≤ k := by positivity
    have x := mul_nonneg (show 0≤rate-2/5 by linarith [rate_bounds.1]) (sq_nonneg (k:ℝ))
    have y := mul_nonneg (show 0≤(k:ℝ)-100000 by linarith) kz
    push_cast
    nlinarith only [x,y,kr]
  have leftPower := Real.rpow_le_rpow (Nat.cast_nonneg N) hN rc
  rw [←Real.rpow_natCast (2:ℝ) e,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at leftPower
  have floor : rate*(k:ℝ)^2-8*k < (labels k:ℝ)+1 := Nat.lt_floor_add_one _
  have tcast : ((labels k-2:ℕ):ℝ) = (labels k:ℝ)-2 := by
    simp only [Nat.cast_sub two,Nat.cast_ofNat]
  have ecast : (e:ℝ) = ((k:ℝ)+1)*((k:ℝ)+1)+3*((k:ℝ)+1) := by
    dsimp [e]
    push_cast <;> ring
  have cost : (e:ℝ)*rate ≤ ((labels k-2:ℕ):ℝ)+((8+5*rate)*(k:ℝ)+4*rate+3) := by
    rw [ecast,tcast]
    nlinarith only [floor]
  have lower : (2:ℝ)^(labels k-2) ≤ (labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := by
    exact_mod_cast logarithmic_stage_count hk lo
  have bound := leftPower.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) cost)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right lower (Real.rpow_nonneg (by norm_num) _))

/-- An inequality at every cutoff beyond the displayed threshold, with no hidden
multiplicative constant. The logarithm and its square root are integer floors. -/
theorem effective_all_cutoffs {N : ℕ} (hn : stageCutoff 100000 ≤ N) :
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^((8+5*rate)*(N.log2.sqrt:ℝ)+4*rate+3) := by
  obtain ⟨k,hk,lo,hi⟩ := stage_window hn
  have npos : 0<N := lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) lo
  have power : (2:ℕ)^(k*k) ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ _)).trans lo
  have logBound := (Nat.le_log2 npos.ne').mpr power
  have kBound : k ≤ N.log2.sqrt := Nat.le_sqrt.mpr logBound
  have lBound : (labels k:ℝ) ≤ N.log2 := by exact_mod_cast (labels_le_square k).trans logBound
  have kReal : (k:ℝ) ≤ N.log2.sqrt := by exact_mod_cast kBound
  have coef : 0≤8+5*rate := by linarith [rate_bounds.1]
  have expBound := add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left kReal coef) (4*rate)) 3
  apply (effective_stage hk lo hi.le).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) expBound)
    (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end DenseSidon.MixedRadix.Critical

#print axioms DenseSidon.MixedRadix.Critical.effective_stage
#print axioms DenseSidon.MixedRadix.Critical.effective_all_cutoffs
