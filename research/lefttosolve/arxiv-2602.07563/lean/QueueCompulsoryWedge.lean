import QueueCompulsoryHold
import QueueHoldingAngle
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueueCompulsoryWedge

open WastlundQueueHoldingProducts WastlundQueueCompulsoryHold WastlundQueueHoldingWedge

theorem single_holding {u : ℂ} {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (ht : 1-u ≠ 0)
    (harg : |(1-u).arg| < Real.pi) : holding a u ≠ 0 := by
  have he := angle_nonzero (L := 1) ht (by simpa using harg)
    ([⟨1,[a]⟩] : List Atom) (by simp [admissible,ha]) (by simp)
  simpa [eval, product] using he

theorem strip_angle {u : ℂ} {a : ℝ} {L : ℕ} (hL : 1 ≤ L) (ps : List Atom)
    (he : ∀ p ∈ ps, ends a p) (hc : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L+1)
    (hm : 0 < (ps.map Atom.weight).sum) (ha : 0 ≤ a ∧ a ≤ 1) (ht : 1-u ≠ 0)
    (hw : (L : ℝ)*|(1-u).arg| < Real.pi) : eval u ps ≠ 0 := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have harg : |(1-u).arg| < Real.pi := lt_of_le_of_lt
    (le_mul_of_one_le_left (abs_nonneg _) hL') hw
  rw [split u ps he]
  apply mul_ne_zero (single_holding ha ht harg)
  exact angle_nonzero ht hw (trim ps) (trim_control ps he hc) (by simpa only [trim_mass] using hm)

theorem continuation {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (ht : 1-u ≠ 0) (hw : ((2*k-2 : ℕ) : ℝ)*|(1-u).arg| < Real.pi) :
    eval u (terminal m n k) ≠ 0 := by
  apply strip_angle (L := 2*k-2) (by omega) (terminal m n k) (terminal_ends (by omega))
  · intro p hp
    obtain ⟨hg,hs⟩ := terminal_control hm hn p hp
    exact ⟨hg,by omega⟩
  · rw [WastlundQueuePhysicalProducts.weights (by omega) hm hn]
    norm_num
  · exact actual_mark hm hn (by omega : 1 ≤ k) (by omega : 0 < 1)
  · exact ht
  · exact hw

theorem integral {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (ht : 1-u ≠ 0) (hw : ((2*k-2 : ℕ) : ℝ)*|(1-u).arg| < Real.pi)
    (hz : ‖argument m n k u‖ < ((m : ℝ)*n)/k) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  rw [WastlundQueuePhysicalProducts.integral_eq_products hk hm hn _ hz]
  exact continuation hk hm hn ht hw

theorem centered {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    {u : ℂ} (hu : ‖u‖ < Real.sin (Real.pi/((2*k-2 : ℕ) : ℝ))) :
    WastlundGhostPhysicalTriangle.registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  obtain ⟨ht,hangle⟩ := centered_angle (show 2 ≤ 2*k-2 by omega) hu
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrad : (0 : ℝ) < (m : ℝ)*n/k := div_pos (mul_pos hm' hn') hk'
  apply integral hk hm hn ht hangle
  have hnorm : ‖u‖ < 1 := hu.trans_le (Real.sin_le_one _)
  rw [argument, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_natCast, Complex.norm_natCast]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hnorm hrad

end WastlundQueueCompulsoryWedge
