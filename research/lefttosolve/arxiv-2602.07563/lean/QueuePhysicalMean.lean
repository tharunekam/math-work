import QueueScaledDeathRow

noncomputable section
namespace WastlundQueuePhysicalMean
open WastlundQueueScaledDeathRow WastlundQueueOccupationRow

def normalized (m n k : ℕ) (z : ℂ) := (k:ℂ)*z/((m:ℂ)*n)
def G (m n k j : ℕ) (z : ℂ) := ((j:ℂ)-1)*pivot m n k j z/((m:ℂ)-j)
def H (m k j : ℕ) : ℂ := (j:ℂ)*((m:ℂ)/k)/((m:ℂ)-j)

theorem normalized_disk {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    {z : ℂ} (hz : ‖z‖ < ((m:ℝ)*n)/k) : ‖normalized m n k z‖ < 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hm' : (0:ℝ) < m := by exact_mod_cast hk.trans_le hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  simp only [normalized,norm_div,norm_mul,Complex.norm_natCast]
  apply (div_lt_one (mul_pos hm' hn')).mpr
  linarith only [(lt_div_iff₀ hk').mp hz]

theorem zero (m n k : ℕ) (z : ℂ) : r m n k z 0=0 := by
  simp [r,v,WastlundQueueDeathBinomial.q]

theorem row {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    (1+G m n k (i+1) z)*r m n k z (i+1)=G m n k (i+1) z*r m n k z i+H m k (i+1) := by
  have e := cleared (d:=0) hk hm hn hi (by omega) hz
  rw [base hk hm hn hz (i+1) hi] at e
  simp only [Nat.cast_zero,zero_add,sub_zero,mul_one] at e
  have hdiff : (m:ℂ)-((i:ℂ)+1) ≠ 0 := sub_ne_zero.mpr (by
    exact_mod_cast (show m ≠ i+1 by omega))
  have hP : pivot m n k (i+1) z=(m:ℂ)-((i:ℂ)+1)*price n k (i+1) z := by
    simp only [pivot,Nat.cast_add,Nat.cast_one]
  simp only [G,H,r,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  generalize hb : (m:ℂ)/k = B at e ⊢
  field_simp [hdiff]
  rw [hP] at e ⊢
  linear_combination e

theorem pivot_identification {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    pivot m n k (i+1) z=(m:ℂ)*(1-Complex.ofReal ((n:ℝ)*((i:ℝ)+1)/
      ((k:ℝ)*((n:ℝ)-k+((i:ℝ)+1))))*normalized m n k z) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans_le hm).ne'
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (hk.trans_le hn).ne'
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hden : (n:ℂ)-k+((i:ℂ)+1) ≠ 0 := by
    have h0 : (0:ℝ) < (n:ℝ)-k+((i:ℝ)+1) := by
      have hle : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    exact_mod_cast h0.ne'
  simp only [pivot,price,normalized,Nat.cast_add,Nat.cast_one,Nat.cast_sub hn]
  push_cast
  field_simp [hm',hn',hk',hden] <;> ring

end WastlundQueuePhysicalMean
