import BinaryHeightSet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Sqrt

namespace DenseSidon.MixedRadix.BinaryHeight

open ActualVolume (labels labels_le_square volume volume_bounds volume_floor mass)
open Critical (rate rate_bounds)
open LogCritical (width)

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



theorem binary_stage {k N : ℕ} (hk : 100000≤k) (lo : capacity k≤N) (hi : N≤capacity (k+1)) :
    (N:ℝ)^rate ≤ ((labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      (2:ℝ)^((8+rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3) := by
  let e:=volume k+3*k+4+width k
  have natcap : N≤2^e := hi.trans (next_entropy_ceiling k).le
  have cap : (N:ℝ)≤(2:ℝ)^e := by exact_mod_cast natcap
  have rc : 0≤rate := by linarith [rate_bounds.1]
  have bound:=Real.rpow_le_rpow (Nat.cast_nonneg N) cap rc
  rw [←Real.rpow_natCast 2 e,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)] at bound
  have count:=logarithmic_stage_count hk lo
  have low : (2:ℝ)^(labels k-2)≤(labels k:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ) := by
    exact_mod_cast count
  have floor : rate*(volume k:ℝ)-8*(width k:ℝ)<(labels k:ℝ)+1 := Nat.lt_floor_add_one _
  have large:=ActualVolume.supply_height hk
  have shift : ((labels k-2:ℕ):ℝ)=(labels k:ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤labels k),Nat.cast_ofNat]
  have exponent : (e:ℝ)*rate≤((labels k-2:ℕ):ℝ)+
      ((8+rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3) := by
    rw [shift]
    dsimp [e]
    push_cast
    nlinarith only [floor]
  have upper:=bound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) exponent)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_natCast] at upper
  exact upper.trans (mul_le_mul_of_nonneg_right low (Real.rpow_nonneg (by norm_num) _))

theorem binary_all_cutoffs {N : ℕ} (hn : capacity 100000≤N) :
    let R:=N.log2.sqrt
    (N:ℝ)^rate ≤ ((N.log2:ℝ)*((Set.Icc 1 N ∩ sidonSet).ncard:ℝ)) *
      ((2*((R:ℝ)+1))^(8+rate) * (2:ℝ)^(3*rate*(R:ℝ)+4*rate+3)) := by
  let R:=N.log2.sqrt
  obtain ⟨k,hk,lo,hi⟩:=capacity_window hn
  have npos:=(capacity_pos k).trans_le lo
  have power : (2:ℕ)^(k*k)≤N :=
    (Nat.pow_le_pow_right (by decide : 0<2) (volume_bounds k).1).trans
      ((volume_floor k).1.trans ((mass_le_capacity k).trans lo))
  have logBound:=(Nat.le_log2 npos.ne').mpr power
  have kBound : k≤R := Nat.le_sqrt.mpr logBound
  have lBound : (labels k:ℝ)≤N.log2 := by exact_mod_cast (labels_le_square k).trans logBound
  have carry : (2:ℕ)^(width k)≤2*(R+1) := by
    have lower:=(Nat.log2_self_le (Nat.succ_ne_zero k)).trans (Nat.add_le_add_right kBound 1)
    rw [width,Nat.pow_succ,Nat.mul_comm 2 (R+1)]
    exact Nat.mul_le_mul_right 2 lower
  have realCarry : (2:ℝ)^(width k)≤2*((R:ℝ)+1) := by exact_mod_cast carry
  have nonneg : (0:ℝ)≤8+rate := by linarith [rate_bounds.1]
  have poly : (2:ℝ)^((8+rate)*(width k:ℝ))≤(2*((R:ℝ)+1))^(8+rate) := by
    rw [mul_comm (8+rate),Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
    exact Real.rpow_le_rpow (by positivity) realCarry nonneg
  have pred : 3*rate*(k:ℝ)+4*rate+3≤3*rate*(R:ℝ)+4*rate+3 := by
    have z : (k:ℝ)≤R := by exact_mod_cast kBound
    linarith only [mul_le_mul_of_nonneg_left z (show 0≤3*rate by linarith [rate_bounds.1])]
  have stage:=binary_stage hk lo hi.le
  rw [show (8+rate)*(width k:ℝ)+3*rate*(k:ℝ)+4*rate+3 =
    (8+rate)*(width k:ℝ)+(3*rate*(k:ℝ)+4*rate+3) by ring,
    Real.rpow_add (by norm_num : (0:ℝ)<2)] at stage
  exact stage.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right lBound (Nat.cast_nonneg _))
    (mul_le_mul poly (Real.rpow_le_rpow_of_exponent_le (by norm_num) pred)
      (Real.rpow_nonneg (by norm_num) _) (by positivity))
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

theorem binary_quantitative_sidon : ∃ A : Set ℕ,A.Infinite ∧ IsSidon A ∧
    ∀ N : ℕ,stageCutoff 100000≤N →
      (N:ℝ)^rate≤((N.log2:ℝ)*((Set.Icc 1 N ∩ A).ncard:ℝ)) *
      ((2*((N.log2.sqrt:ℝ)+1))^(8+rate) * (2:ℝ)^(3*rate*(N.log2.sqrt:ℝ)+4*rate+3)) := by
  have slotsSmall:=slots_le 100000
  have log : (100000:ℕ).log2+1=17 := by decide
  have add : 100000+slots 100000≤2*100000 := by omega
  have bound : capacity 100000≤ActualVolume.cutoff 100000 := by
    rw [capacity_eq,ActualVolume.cutoff,mul_right_comm,←Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) add)
  exact ⟨sidonSet,sidonSet_infinite,sidonSet_sidon,fun _ h =>
    binary_all_cutoffs (bound.trans ((ActualVolume.cutoff_upper _).trans h))⟩

end DenseSidon.MixedRadix.BinaryHeight
#print axioms DenseSidon.MixedRadix.BinaryHeight.binary_stage
#print axioms DenseSidon.MixedRadix.BinaryHeight.binary_quantitative_sidon
