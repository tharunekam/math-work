import W863FormCoordinates
import W863Veronese
import W863VeroneseSmooth

/-! Pulling a registered test back from the Veronese image to its source.
The full global smoothness assertion uses finite-dimensional form coordinates.
Closedness is naturality of exterior differentiation and the type condition is
tested on the genuine holomorphic tensor-square of each homogeneous chart lift. -/
namespace W863VeronesePullback

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863LinearPlanes
open scoped ContDiff

noncomputable def square (n : ℕ) (M : HSpace n) : HSpace (dim n n) := matrixTensor M M

theorem contDiff_square (n : ℕ) (r : ℕ∞ω) : ContDiff ℝ r (square n) := by
  apply contDiff_pi.mpr
  intro q
  let i := (index n n).symm q.1
  let j := (index n n).symm q.2
  have hc (a : Fin (n+1) × Fin (n+1)) :
      ContDiff ℝ r (fun M : HSpace n => M a) :=
    (contDiff_pi.mp (contDiff_id : ContDiff ℝ r (id : HSpace n → HSpace n))) a
  exact (hc (i.1,j.1)).mul (hc (i.2,j.2))

noncomputable abbrev pull {n j : ℕ} (form : AmbientForm (HSpace (dim n n)) j) :
    AmbientForm (HSpace n) j := W863FormCoordinates.pull (square n) form

theorem contDiff_pull {n j : ℕ} {r : ℕ∞ω} (form : AmbientForm (HSpace (dim n n)) j)
    (hω : ContDiff ℝ r form) : ContDiff ℝ r (pull form) :=
  W863FormCoordinates.contDiff_pull (square n) form hω (contDiff_square n r)
    ((contDiff_square n (r+1)).fderiv_right le_rfl)

theorem test {n d k : ℕ} {X : Set (HSpace n)} {form : AmbientForm (HSpace (dim n n)) (2*k)}
    (ht : OffDiagonalTest (W863Veronese.image X) d k form) :
    OffDiagonalTest X d k (pull form) := by
  obtain ⟨smooth,a,b,deg,off,law⟩ := ht
  refine ⟨fun r => contDiff_pull form (smooth r),a,b,deg,off,?_⟩
  intro U g lift u hu
  let S := square n
  let f : HChartSpace d → HSpace n := fun t => projPt (g t)
  let G : HChartSpace d → Coordinates (dim n n) := fun t => tensor (g t) (g t)
  let D := fderiv ℝ f u
  let L := fderiv ℝ S (f u)
  let B := fderiv ℝ (fun t => projPt (G t)) u
  have hg (t : HChartSpace d) (h : t ∈ U) :=
    (lift.2.1 t h).differentiableAt (lift.1.mem_nhds h)
  have big : HolLiftInto (W863Veronese.image X) U G := by
    refine ⟨lift.1, ?_, ?_⟩
    · exact fun t h => (W863Veronese.differentiableAt_squareLift (hg t h)).differentiableWithinAt
    · intro t h
      exact ⟨tensor_ne_zero (lift.2.2 t h).1 (lift.2.2 t h).1,
        projPt (g t), (lift.2.2 t h).2, (projPt_tensor (g t) (g t)).symm⟩
  have param : (fun t => projPt (G t)) = S ∘ f := funext fun t => projPt_tensor (g t) (g t)
  have df : DifferentiableAt ℝ f u :=
    (W863SegreDifferential.differentiableAt_projector _ (lift.2.2 u hu).1).comp u
      ((hg u hu).restrictScalars ℝ)
  have chain : B = L.comp D := by
    change fderiv ℝ (fun t => projPt (G t)) u = _
    rw [param]
    exact fderiv_comp u ((contDiff_square n 1).differentiable one_ne_zero _) df
  have factor (v : HChartSpace d) : B v = L (D v) := DFunLike.congr_fun chain v
  have point : projPt (G u) = S (f u) := congrFun param u
  obtain ⟨closed,weight⟩ := law U G big u hu
  constructor
  · intro v
    have atTarget := closed v
    change extDeriv form (projPt (G u)) (fun i => B (v i)) = 0 at atTarget
    have ext : extDeriv (pull form) (f u) = (extDeriv form (S (f u))).compContinuousLinearMap L :=
      extDeriv_pullback ((smooth 1).differentiable one_ne_zero _) (contDiff_square n 2).contDiffAt (by simp)
    change extDeriv (pull form) (f u) (fun i => D (v i)) = 0
    rw [ext]
    change extDeriv form (S (f u)) (fun i => L (D (v i))) = 0
    simpa only [point, factor] using atTarget
  · intro z hz v
    have atTarget := weight z hz v
    change form (projPt (G u)) (fun i => B (z • v i)) =
      (z^a * (star z)^b) * form (projPt (G u)) (fun i => B (v i)) at atTarget
    change form (S (f u)) (fun i => L (D (z • v i))) =
      (z^a * (star z)^b) * form (S (f u)) (fun i => L (D (v i)))
    simpa only [point, factor] using atTarget

end W863VeronesePullback
