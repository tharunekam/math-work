import QueueHoldingStages
import SlitHoldingBound

noncomputable section
open scoped BigOperators

namespace WastlundQueueHoldingProducts

def slitArgument (w : ℂ) : ℂ := 4*w/(1+w)^2

/-- Algebraic identification of one actual holding with the slit-disk factor. -/
theorem slit_holding (a : ℝ) {w : ℂ} (hw : 1+w ≠ 0) :
    holding a (slitArgument w) = WastlundSlitHolding.holding a w := by
  have hf : 1 - (a : ℂ)*slitArgument w = WastlundSlitHolding.denominator a w/(1+w)^2 := by
    unfold slitArgument WastlundSlitHolding.denominator
    field_simp [hw] <;> ring
  rw [holding, hf, WastlundSlitHolding.holding, inv_div]

theorem slit_product (xs : List ℝ) {w : ℂ} (hw : 1+w ≠ 0) :
    product (slitArgument w) xs = WastlundSlitHolding.path w xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [product, WastlundSlitHolding.path, slit_holding a hw, ih]

/-- Uniform bound for an explicit finite positive mixture with multiplicity. -/
theorem list_slit_bound {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (hR : R < 1)
    (ps : List Atom) (L : ℕ) (ha : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L) :
    ‖eval (slitArgument w) ps‖ ≤ (ps.map Atom.weight).sum * (WastlundSlitHolding.bound R)^L := by
  have hw' : 1+w ≠ 0 := by
    intro hz
    have he : w = -1 := by linear_combination hz
    have ht := hw.trans_lt hR
    simpa [he] using ht
  have hR0 : 0 ≤ R := (norm_nonneg w).trans hw
  have hr : 1 ≤ (1+R)/(1-R) := (one_le_div (sub_pos.mpr hR)).mpr (by linarith)
  have hb : 1 ≤ WastlundSlitHolding.bound R := by
    unfold WastlundSlitHolding.bound
    nlinarith [sq_nonneg ((1+R)/(1-R)-1)]
  induction ps with
  | nil => simp [eval]
  | cons p ps ih =>
    obtain ⟨hp,hsize⟩ := ha p (by simp)
    have htail := ih (fun q hq => ha q (List.mem_cons_of_mem _ hq))
    have hprod : ‖product (slitArgument w) p.scales‖ ≤ (WastlundSlitHolding.bound R)^L := by
      rw [slit_product p.scales hw']
      exact (WastlundSlitHolding.path_bound hw hR p.scales hp.2).trans
        (pow_le_pow_right₀ hb hsize)
    calc
      ‖eval (slitArgument w) (p::ps)‖
        ≤ ‖(p.weight : ℂ)*product (slitArgument w) p.scales‖ + ‖eval (slitArgument w) ps‖ :=
          norm_add_le _ _
      _ ≤ p.weight * (WastlundSlitHolding.bound R)^L +
          (ps.map Atom.weight).sum * (WastlundSlitHolding.bound R)^L := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hprod hp.1) htail
      _ = _ := by simp [add_mul]

/-- Slit estimate directly for the terminal transform of the original queue. -/
theorem terminal_slit_bound {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    {R : ℝ} {w : ℂ} (hw : ‖w‖ ≤ R) (hR : R < 1)
    (h : (∑ r ∈ Finset.range (k+1), WastlundQueueOccupationRow.stages m n k 0 k r) = 1) :
    ‖∑ r ∈ Finset.range (k+1),
      WastlundQueueOccupationRow.stages m n k (argument m n k (slitArgument w)) k r‖
      ≤ (WastlundSlitHolding.bound R)^(2*k-1) := by
  rw [← eval_terminal]
  have ht := list_slit_bound hw hR (terminal m n k) (2*k-1) (terminal_control hm hn)
  simpa only [terminal_mass m n k h, one_mul] using ht

end WastlundQueueHoldingProducts
