import QueueSaturatedStripping
import QueueCompulsoryWedge

noncomputable section
namespace WastlundQueueSaturatedWedge

open WastlundQueueHoldingProducts WastlundQueueCompulsoryHold WastlundQueueSaturatedStripping
open WastlundQueueHoldingWedge WastlundQueueCompulsoryWedge

theorem continuation {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {u : ℂ}
    (ht : 1-u ≠ 0) (hw : ((2*k-3 : ℕ) : ℝ)*|(1-u).arg| < Real.pi) :
    eval u (terminal k n k) ≠ 0 := by
  obtain ⟨i,rfl⟩ : ∃ i, k=i+2 := ⟨k-2,by omega⟩
  have hm : ((inner n i).map Atom.weight).sum = 1 := by
    have he := split_last n i 0
    rw [eval_zero,eval_zero,WastlundQueuePhysicalProducts.weights (by omega) le_rfl hn] at he
    simp only [holding,mul_zero,sub_zero,inv_one,one_mul,Complex.ofReal_one] at he
    exact_mod_cast he.symm
  rw [split_last, lastMark_one hn]
  apply mul_ne_zero (by simpa [holding] using inv_ne_zero ht)
  apply strip_angle (L := 2*(i+2)-3) (by omega) (inner n i) (inner_ends n i)
  · intro p hp
    obtain ⟨hg,hs⟩ := inner_control hn p hp
    exact ⟨hg,by omega⟩
  · rw [hm]
    norm_num
  · exact actual_mark le_rfl hn (by omega : 1 ≤ i+2) (by omega : 0 < 1)
  · exact ht
  · exact hw

theorem integral {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {u : ℂ}
    (ht : 1-u ≠ 0) (hw : ((2*k-3 : ℕ) : ℝ)*|(1-u).arg| < Real.pi)
    (hz : ‖argument k n k u‖ < ((k : ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k k n (argument k n k u) ≠ 0 := by
  rw [WastlundQueuePhysicalProducts.integral_eq_products hk le_rfl hn _ hz]
  exact continuation hk hn ht hw

theorem centered {n k : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) {u : ℂ}
    (hu : ‖u‖ < Real.sin (Real.pi/((2*k-3 : ℕ) : ℝ))) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k k n (argument k n k u) ≠ 0 := by
  obtain ⟨ht,hangle⟩ := centered_angle (show 2 ≤ 2*k-3 by omega) hu
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply integral (by omega) hn ht hangle
  have hnorm : ‖u‖ < 1 := hu.trans_le (Real.sin_le_one _)
  simp only [argument, norm_mul, norm_div, Complex.norm_natCast]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hnorm (div_pos (mul_pos hk' hn') hk')

end WastlundQueueSaturatedWedge
