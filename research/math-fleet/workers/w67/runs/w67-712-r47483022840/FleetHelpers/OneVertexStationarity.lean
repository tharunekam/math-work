import FleetHelpers.BoxProductMean

namespace FleetHelpers.OneVertexStationarity
open FleetHelpers.BoxProductMean
noncomputable section

theorem square_mean {α : Type*} (M : Mean α) (f : α → ℝ) :
    (M.avg f)^2 ≤ M.avg (fun i => (f i)^2) := by
  have h (i : α) : -(M.avg f)^2+2*(M.avg f)*f i ≤ (f i)^2 := by
    nlinarith only [sq_nonneg (f i-M.avg f)]
  have bound := M.mono _ _ h
  rw [affine] at bound
  nlinarith only [bound]

/-- A single rooted-edge extension can be tested against any bounded rooted statistic.
This finite inequality is independent of the size of that statistic. -/
theorem covariance {α : Type*} (M : Mean α) (w d : α → ℝ) (p : ℝ)
    (lo : ∀ i,0≤w i) (hi : ∀ i,w i≤1) :
    (M.avg (fun i => w i*(d i-p)))^2 ≤ M.avg (fun i => (d i-p)^2) := by
  apply (square_mean M (fun i => w i*(d i-p))).trans
  apply M.mono
  intro i
  have cap : (w i)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hi i)) (show 0≤1+w i by linarith [lo i])]
  simpa only [mul_pow,one_mul] using mul_le_mul_of_nonneg_right cap (sq_nonneg (d i-p))

theorem vanishing {α : Type*} (M : Mean α) (w d : α → ℝ) (p : ℝ)
    (lo : ∀ i,0≤w i) (hi : ∀ i,w i≤1) (stationary : M.avg (fun i => (d i-p)^2)=0) :
    M.avg (fun i => w i*(d i-p))=0 := by
  have h := covariance M w d p lo hi
  rw [stationary] at h
  nlinarith only [h,sq_nonneg (M.avg (fun i => w i*(d i-p)))]

end
end FleetHelpers.OneVertexStationarity
