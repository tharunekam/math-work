import QueuePhysicalMean
import QueueStageGeometry

noncomputable section
namespace WastlundQueuePhysicalGeometry
open WastlundQueuePhysicalMean WastlundQueueOccupationRow WastlundQueueScaledDeathRow
open WastlundQueueCenteredPivot WastlundQueueStageGeometry

def mark (n k J : ℕ) : ℝ := (n:ℝ)*J/((k:ℝ)*((n:ℝ)-k+J))
def X (m n k J : ℕ) (z : ℂ) : ℂ := pivot m n k J z/(m:ℂ)
def thin (m J : ℕ) : ℝ := (J:ℝ)/m

theorem mark_bounds {n k J : ℕ} (hk : 0 < k) (hn : k ≤ n) (hJ : 0 < J) (hjk : J ≤ k) :
    0 ≤ mark n k J ∧ mark n k J ≤ 1 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (J:ℝ) ≤ k := by exact_mod_cast hjk
  have hden : 0 < (k:ℝ)*((n:ℝ)-k+J) := mul_pos hk' (by linarith)
  unfold mark
  refine ⟨div_nonneg (by positivity) hden.le,(div_le_one hden).mpr ?_⟩
  nlinarith only [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hj')]

theorem shape {m n k i : ℕ} (z : ℂ) (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    X m n k (i+1) z = 1-(mark n k (i+1):ℂ)*normalized m n k z := by
  have he := pivot_identification (i:=i) z hk hm hn
  have hne : (m:ℂ)≠0 := by exact_mod_cast (hk.trans_le hm).ne'
  apply (div_eq_iff hne).mpr
  rw [he,mul_comm (m:ℂ)]
  simp only [mark,Nat.cast_add,Nat.cast_one]

theorem normalize {m n k i d : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hd : d ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    gain (i+1) (thin m (i+1)) (X m n k (i+1) z) d *
      (1+(d:ℂ)*gamma m n k (i+1) z)=1 := by
  let x := X m n k (i+1) z
  have hs : x=1-(mark n k (i+1):ℂ)*normalized m n k z := shape z hk hm.le hn
  have hx : 0 < x.re := by
    rw [hs]
    exact (disk_geometry _ _ (mark_bounds hk hn (by omega) hi).1
      (mark_bounds hk hn (by omega) hi).2 (normalized_disk hk hm.le hn hz)).1
  have hnz : x ≠ 0 := by intro h; rw [h,Complex.zero_re] at hx; exact lt_irrefl _ hx
  have ht : thin m (i+1) < 1 := by
    unfold thin
    apply (div_lt_one (by exact_mod_cast (hk.trans hm : 0 < m))).mpr
    exact_mod_cast (hi.trans_lt hm)
  obtain ⟨hy,hy1⟩ := frac_bounds (by omega : 0 < i+1) hd
  apply WastlundQueueCenteredPivot.normalize hnz (den_ne ht hy hy1 hx)
  dsimp only [thin,fraction,x,X,gamma]
  push_cast
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast (hk.trans hm).ne'
  have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1≠0 by omega)
  have hP := pivot_ne hk hm hn hi hz
  field_simp [hm',hj,hP]
  simp only [pivot,Nat.cast_add,Nat.cast_one]
  ring

theorem row_geometry {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    thin m (i+1) ≤ 1/30 ∧ 0 < (X m n k (i+1) z).re ∧
      1/2 ≤ ((X m n k (i+1) z)⁻¹).re := by
  refine ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg m)).trans hthin,?_⟩
  rw [shape z hk hm.le hn]
  exact disk_geometry _ _ (mark_bounds hk hn (by omega) hi).1 (mark_bounds hk hn (by omega) hi).2
    (normalized_disk hk hm.le hn hz)

end WastlundQueuePhysicalGeometry
