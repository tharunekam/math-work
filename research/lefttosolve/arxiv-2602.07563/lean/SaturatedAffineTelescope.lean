import SaturatedPoleTelescope

noncomputable section
namespace WastlundSaturatedPoleTelescope

/-- The one-deficit cancellation is independent of the spectral parameter:
any pair of neighboring denominators s+c*T and s+c*(T-1) may be used.
This is the local algebra behind both rectangular Laurent computations. -/
theorem affine_balance (m s T c : ℝ) (hs : 1 < s) (hD : s+c*(T-1) ≠ 0) :
    (m-s+1+T)/(s-1) + T*s/((s-1)*(s+c*(T-1))) +
      (s/(s-1)*(s+c*T)/(s+c*(T-1)))*(T*(T-1)/s) -
      ((T+1)*T/(s-1)) = (m-s+1)/(s-1) := by
  have hs' : s-1 ≠ 0 := by linarith
  have hs0 : s ≠ 0 := by linarith
  field_simp [hs',hs0,hD] <;> ring

end WastlundSaturatedPoleTelescope
