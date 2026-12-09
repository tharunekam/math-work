import QueueScaledDeathRow

noncomputable section
namespace WastlundQueueActualCentered
open WastlundQueueBinomialTranslation WastlundQueueScaledDeathRow

def centered (m n k : ℕ) (z : ℂ) (j d : ℕ) := tr (-r m n k z j) d (v m n k z j)
def previous (m n k : ℕ) (z : ℂ) (i d : ℕ) :=
  if d ≤ i then centered m n k z i d else 0

theorem move_center (m n k i d : ℕ) (z : ℂ) :
    tr (r m n k z i-r m n k z (i+1)) d (centered m n k z i)=
    tr (-r m n k z (i+1)) d (v m n k z i) := by
  unfold centered
  rw [combine]
  congr 1
  ring

theorem previous_eq (m n k i d : ℕ) (z : ℂ) (hd : d ≤ i) (s : ℂ) :
    tr s d (previous m n k z i)=tr s d (centered m n k z i) := by
  apply locality
  intro l hl
  simp [previous,hl.trans hd]

theorem mean_cancel {m n k i : ℕ} {z : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hz : ‖z‖ < ((m:ℝ)*n)/k) :
    gamma m n k (i+1) z*r m n k z (i+1)-forcing m n k (i+1) z =
      (1-1/((i:ℂ)+1))*(r m n k z i-r m n k z (i+1))-r m n k z (i+1)*(1/((i:ℂ)+1)) := by
  have h := flow hk hm hn hi hz 1 (by omega)
  simp only [Nat.cast_one,one_mul,lower,Nat.sub_self,base hk hm hn hz (i+1) hi,mul_one] at h
  unfold r
  linear_combination h

theorem row {m n k i l : ℕ} {z T : ℂ} (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hi : i+1 ≤ k) (hl : l+1 ≤ i+1) (hz : ‖z‖ < ((m:ℝ)*n)/k)
    (hT : T*(1+((l:ℂ)+1)*gamma m n k (i+1) z)=1) :
    let J := ((i:ℂ)+1)
    let D := ((l:ℂ)+1)
    let δ := r m n k z i-r m n k z (i+1)
    let f := previous m n k z i
    let t := centered m n k z (i+1)
    t (l+1)=((1-D/J)*T)*tr δ (l+1) f-
      D*T*(1-1/J)*δ*t l + D*T*(r m n k z (i+1)/J)*(t l-tr δ l f) := by
  dsimp only
  have hr := WastlundQueueTrueCenter.translated l (r m n k z (i+1))
    (gamma m n k (i+1) z) (forcing m n k (i+1) z) (1/((i:ℂ)+1))
    (v m n k z (i+1)) (v m n k z i) (fun d hd => flow hk hm hn hi hz d (hd.trans hl))
  have h := WastlundQueueTrueCenter.mean_row _ _ _ _ _ _ _ _ _ _ _ hT
    (mean_cancel hk hm hn hi hz) hr
  have hmove := move_center m n k i l z
  have hmove' := move_center m n k i (l+1) z
  have hlow := previous_eq m n k i l z (by omega) (r m n k z i-r m n k z (i+1))
  rw [←hmove,←hmove',←hlow] at h
  by_cases hli : l+1 ≤ i
  · rw [←previous_eq m n k i (l+1) z hli] at h
    unfold centered
    linear_combination h
  · have hel : l=i := by omega
    subst l
    have hj : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (show i+1≠0 by omega)
    rw [div_self hj,sub_self,zero_mul,zero_mul] 
    have hunit : ((i:ℂ)+1)*(1/((i:ℂ)+1))=1 := by field_simp
    rw [hunit,sub_self,zero_mul,zero_mul] at h
    rw [show ((i:ℂ)+1)*T*(r m n k z (i+1)/((i:ℂ)+1))=T*r m n k z (i+1) by field_simp [hj]]
    unfold centered
    linear_combination h

end WastlundQueueActualCentered
