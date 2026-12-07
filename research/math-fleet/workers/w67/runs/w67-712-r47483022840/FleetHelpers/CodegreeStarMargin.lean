import FleetHelpers.BoxCertificateMargin

namespace FleetHelpers.CodegreeStarMargin
open FleetHelpers.BoxProductMean
noncomputable section

def cutoff : ℝ := 55778893753566019076777666934098/100000000000000000000000000000000

/-- Average the exact integer columns. Each five-star is marked by its unordered central pair. -/
theorem polynomial {ι : Type*} (M : Mean ι) (c stars edges : ι → ℝ) (p : ℝ)
    (released : 322560000000000000*p ≤ M.avg c)
    (five : 21*p^5 ≤ M.avg stars) (edge_mean : M.avg edges = 35*p)
    (columns : ∀ i, 3*c i+8400405404*stars i+11239539306*edges i ≤
      3*179920412317534044+17*11239539306) :
    322560131127958570*p+58802837828*p^5 ≤ 179920476008256778 := by
  have h := M.mono _ _ columns
  simp only [M.add,M.scale,constant,edge_mean] at h
  linarith only [h,released,five]

theorem numeric {p : ℝ} (h : 322560131127958570*p+58802837828*p^5 ≤ 179920476008256778) :
    p < cutoff := by
  by_contra! hp
  have h₀ : 0 ≤ cutoff := by norm_num [cutoff]
  have hh := pow_le_pow_left₀ h₀ hp 5
  have exceeds : (179920476008256778:ℝ) < 322560131127958570*cutoff+58802837828*cutoff^5 := by
    norm_num [cutoff]
  linarith only [h,hp,hh,exceeds]

end
end FleetHelpers.CodegreeStarMargin
