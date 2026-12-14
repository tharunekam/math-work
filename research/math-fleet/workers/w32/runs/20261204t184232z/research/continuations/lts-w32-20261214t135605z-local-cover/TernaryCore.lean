import FormalConjectures.ErdosProblems.«661»

namespace W32TernaryCore

theorem mandatory_mass_identity
    (a₁ a₂ c b₁ b₂ d : ℝ)
    (ha : a₁+a₂+c=1) (hb : b₁+b₂+d=1) :
    c+d+a₁*b₁+a₂*b₂ = 1-(a₁*b₂+a₂*b₁)+c*d := by
  have ha' : a₁+a₂=1-c := by linarith
  have hb' : b₁+b₂=1-d := by linarith
  have h : (a₁+a₂)*(b₁+b₂)=(1-c)*(1-d) := by rw [ha', hb']
  nlinarith only [h]

theorem combined_budget (S U E W N K ell D : ℝ)
    (hN : 0 ≤ N) (hE : S-W+U ≤ E) (hD : E ≤ D)
    (h : N*(W-E/4) ≤ K*(S+ell)) :
    N*(S+U-5*D/4) ≤ K*(S+ell) := by
  have h1 : S+U-5*D/4 ≤ W-E/4 := by linarith
  exact le_trans (mul_le_mul_of_nonneg_left h1 hN) h

end W32TernaryCore
