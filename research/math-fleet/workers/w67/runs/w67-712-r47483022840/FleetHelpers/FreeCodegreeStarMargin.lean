import FleetHelpers.BoxCertificateMargin

namespace FleetHelpers.FreeCodegreeStarMargin
open FleetHelpers.BoxProductMean
noncomputable section

def cutoff : ℝ := 55778893474463602243072523814881/100000000000000000000000000000000

/-- Average the exact integer columns. Each five-star is marked by its unordered central pair. -/
theorem polynomial {ι : Type*} (M : Mean ι) (c stars edges : ι → ℝ) (p : ℝ)
    (released : 322560000000000000*p ≤ M.avg c)
    (five : 21*p^5 ≤ M.avg stars) (edge_mean : M.avg edges = 35*p)
    (columns : ∀ i, 24*c i+52546344352*stars i+78923640288*edges i ≤
      24*179920412317534044+15*78923640288+91891235616) :
    11520004110606265*p+1642073261*p^5 ≤ 6425730909771811 := by
  have h := M.mono _ _ columns
  simp only [M.add,M.scale,constant,edge_mean] at h
  linarith only [h,released,five]

theorem numeric {p : ℝ} (h : 11520004110606265*p+1642073261*p^5 ≤ 6425730909771811) :
    p < cutoff := by
  by_contra! hp
  have h₀ : 0 ≤ cutoff := by norm_num [cutoff]
  have hh := pow_le_pow_left₀ h₀ hp 5
  have exceeds : (6425730909771811:ℝ) < 11520004110606265*cutoff+1642073261*cutoff^5 := by
    norm_num [cutoff]
  linarith only [h,hp,hh,exceeds]

end
end FleetHelpers.FreeCodegreeStarMargin
