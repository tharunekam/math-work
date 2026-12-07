import FleetHelpers.BoxProductForcing

namespace FleetHelpers.BoxCertificateMargin
open FleetHelpers.BoxProductMean
open Filter
noncomputable section

def slope322 : ℝ := 3018212961/2560000000000000
def slope133 : ℝ := 775648717/3840000000000000
def headline : ℝ := 14993367693127837/26880000000000000
def cutoff : ℝ := 55778897455368611978713042554077/100000000000000000000000000000000

/-- Collisions and sampling without replacement differ by a term that tends to zero. -/
theorem limiting_moment {d q e : ℕ → ℝ} {p b : ℝ} (k : ℕ)
    (hd : Tendsto d atTop (nhds p)) (hq : Tendsto q atTop (nhds b))
    (he : Tendsto e atTop (nhds 0)) (finite : ∀ᶠ n in atTop, (d n)^k ≤ q n+e n) :
    p^k ≤ b := by
  have h := le_of_tendsto_of_tendsto (hd.pow k) (hq.add he) finite
  simpa only [add_zero] using h

/-- Each frequency is for a fixed marked partition. The certificate gives the majorant on the same distribution. -/
theorem aggregate {ι : Type*} (M : Mean ι) (col box322 box133 : ι → ℝ) (p : ℝ)
    (majorant : p ≤ M.avg col) (h₁ : p^12 ≤ M.avg box322) (h₂ : p^9 ≤ M.avg box133)
    (columns : ∀ i, col i+slope322*box322 i+slope133*box133 i ≤ headline) :
    p+slope322*p^12+slope133*p^9 ≤ headline := by
  have H := M.mono _ _ columns
  simp only [M.add,M.scale,constant] at H
  have ha : 0 ≤ slope322 := by norm_num [slope322]
  have hb : 0 ≤ slope133 := by norm_num [slope133]
  exact (add_le_add (add_le_add majorant (mul_le_mul_of_nonneg_left h₁ ha))
    (mul_le_mul_of_nonneg_left h₂ hb)).trans H

theorem sign_at_cutoff : headline < cutoff+slope322*cutoff^12+slope133*cutoff^9 := by
  norm_num [headline,cutoff,slope322,slope133]

theorem numeric_bound {p : ℝ} (h : p+slope322*p^12+slope133*p^9 ≤ headline) : p < cutoff := by
  by_contra! hz
  have h₀ : 0 ≤ cutoff := by norm_num [cutoff]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hz 12)
    (show 0 ≤ slope322 by norm_num [slope322])
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hz 9)
    (show 0 ≤ slope133 by norm_num [slope133])
  exact (not_lt_of_ge ((add_le_add (add_le_add hz ha) hb).trans h)) sign_at_cutoff

theorem quantitative {ι : Type*} (M : Mean ι) (col box322 box133 : ι → ℝ) (p : ℝ)
    (majorant : p ≤ M.avg col) (h₁ : p^12 ≤ M.avg box322) (h₂ : p^9 ≤ M.avg box133)
    (columns : ∀ i, col i+slope322*box322 i+slope133*box133 i ≤ headline) : p < cutoff :=
  numeric_bound (aggregate M col box322 box133 p majorant h₁ h₂ columns)

end
end FleetHelpers.BoxCertificateMargin
