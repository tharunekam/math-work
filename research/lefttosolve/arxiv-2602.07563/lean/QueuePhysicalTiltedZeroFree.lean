import QueueTiltedZeroFree
import QueuePhysicalProducts

noncomputable section
namespace WastlundQueuePhysicalTiltedZeroFree
open WastlundQueueHoldingProducts WastlundQueuePhysicalProducts
open WastlundGhostPhysicalTriangle

/-- A cone based at the first pole: it includes the entire real interval
through the catalog disk, up to arbitrary distances from the boundary point. -/
theorem cone {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) (u : ℂ)
    (hx : u.re < 1) (hy : 2*((2*k-1:ℕ):ℝ)*|u.im| < 1-u.re) :
    eval u (terminal m n k) ≠ 0 := by
  let d : ℝ := 1-u.re
  have hd : 0 < d := sub_pos.mpr hx
  have hdc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let v := (u-(u.re:ℂ))/(d:ℂ)
  have hnum : u - (u.re:ℂ) = (u.im:ℂ)*Complex.I := by
    linear_combination -(Complex.re_add_im u)
  have hv : ‖v‖ = |u.im|/d := by
    simp only [v,norm_div,hnum,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hd]
  have he : (u.re:ℂ)+(1-(u.re:ℂ))*v = u := by
    have hcast : (1-(u.re:ℂ)) = (d:ℂ) := by simp [d]
    rw [hcast]
    dsimp only [v]
    field_simp [hdc] <;> ring
  have hl : 2*((2*k-1:ℕ):ℝ)*‖v‖ < 1 := by
    rw [hv,← mul_div_assoc,div_lt_iff₀ hd,one_mul]
    exact hy
  have hw : 0 < ((terminal m n k).map Atom.weight).sum := by
    rw [weights hk hm hn]
    exact zero_lt_one
  exact he ▸ WastlundQueueTiltedZeroFree.nonzero hx v (terminal m n k)
    (2*k-1) (terminal_control hm hn) hw hl

/-- The cone theorem for the physical integral on its registered disk. -/
theorem physical {m n k : ℕ} (hk : 2 ≤ k) (hm : k ≤ m) (hn : k ≤ n) (u : ℂ)
    (hx : u.re < 1) (hy : 2*((2*k-1:ℕ):ℝ)*|u.im| < 1-u.re)
    (hz : ‖argument m n k u‖ < ((m:ℝ)*n)/k) :
    registeredIntegralValue k m n (argument m n k u) ≠ 0 := by
  rw [integral_eq_products hk hm hn u hz]
  exact cone (by omega) hm hn u hx hy

end WastlundQueuePhysicalTiltedZeroFree
