import QueueActualCentered
import QueuePhysicalGeometry
import QueueMomentStage

noncomputable section
namespace WastlundQueuePhysicalCenteredBounds
open WastlundQueueScaledDeathRow WastlundQueueActualCentered WastlundQueueStageGeometry
open WastlundQueuePhysicalGeometry WastlundQueueMomentUnits WastlundQueueEnergyRadius

def energy (m n k : ℕ) (z : ℂ) (j : ℕ) : ℝ :=
  max ‖r m n k z j-r m n k z (j-1)‖ (‖r m n k z j‖/(j:ℝ))

theorem nonnegative (m n k : ℕ) (z : ℂ) (j : ℕ) : 0 ≤ energy m n k z j :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem all_degrees {m n k : ℕ} (z : ℂ) (hk : 0 < k) (hm : k < m) (hn : k ≤ n)
    (hthin : (k:ℝ)/m ≤ 1/30) (hz : ‖z‖ < ((m:ℝ)*n)/k) (i : ℕ) (hi : i ≤ k) :
    ∀ d ≤ i, ‖centered m n k z i d‖ ≤ size (radius k (energy m n k z) i) d := by
  induction i with
  | zero =>
    intro d hd
    have : d=0 := by omega
    subst d
    simp [centered,WastlundQueueBinomialTranslation.tr,base hk hm hn hz 0 (by omega),size]
  | succ i ih =>
    let J := i+1
    let b := radius k (energy m n k z) J
    let a := radius k (energy m n k z) i
    let E := energy m n k z J
    let s := r m n k z i-r m n k z J
    let p := r m n k z J/(J:ℂ)
    let x := X m n k J z
    let t := thin m J
    have hJ : 0 < J := by dsimp [J]; omega
    have hJk : J ≤ k := hi
    have hJ0 : (0:ℝ) ≤ J := by positivity
    have hs : ‖s‖ ≤ E := by
      simp only [E,energy,J,Nat.add_sub_cancel,s,norm_sub_rev (r m n k z i)]
      exact le_max_left _ _
    have hp : ‖p‖ ≤ E := by
      simp only [p,E,energy,norm_div,Complex.norm_natCast]
      exact le_max_right _ _
    have hf (l : ℕ) (hl : l ≤ J) : ‖previous m n k z i l‖ ≤ size a l := by
      by_cases h : l ≤ i
      · simpa only [previous,if_pos h] using ih (by omega) l h
      · simp only [previous,if_neg h,norm_zero]
        exact (WastlundQueueMomentUnits.positive (WastlundQueueEnergyRadius.positive hk _ i) l).le
    obtain ⟨ht,hx,hix⟩ := row_geometry hk hm hn hi hthin hz
    obtain ⟨ha,hT,hy,hgap⟩ := all_bounds hJ t x ht hx hix
    apply WastlundQueueMomentStage.bound J a b E s p (keep J) (previous m n k z i)
      (centered m n k z J) (carry J t x) (gain J t x) (previousFraction J)
      (WastlundQueueEnergyRadius.positive hk _ i).le (WastlundQueueEnergyRadius.positive hk _ J)
      (nonnegative m n k z J) (step hk _ i) hs hp (keep_bound hJ) hf
    · exact base hk hm hn hz J hi
    · exact first_center hk hm hn hz J hi
    · intro l hl
      have hnorm : gain J t x (l+1)*(1+((l:ℂ)+1)*gamma m n k J z)=1 := by
        simpa only [Nat.cast_add,Nat.cast_one] using
          (WastlundQueuePhysicalGeometry.normalize hk hm hn hi hl hz)
      have h := WastlundQueueActualCentered.row hk hm hn hi hl hz hnorm
      dsimp only [carry,WastlundQueueCenteredPivot.A,keep,s,p,gain,fraction,J] at h ⊢
      push_cast at h ⊢
      exact h
    · exact ha
    · exact hT
    · exact fun l _ => WastlundQueueStageGeometry.coeff hJ t x l
    · exact hy
    · exact hgap

end WastlundQueuePhysicalCenteredBounds
