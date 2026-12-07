import WilsonStripBoundary

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory
open scoped BigOperators

def stackedContour {G : Type*} [Group G] (horizontal right left : ℕ → G) (height : ℕ) : G :=
  horizontal 0 * prefix right height * (horizontal height)⁻¹ * (prefix left height)⁻¹

theorem stack_stokes {G : Type*} [Group G] (horizontal right left : ℕ → G) (height : ℕ) :
    stackedContour horizontal right left height = word height fun j =>
      oriented false (prefix left j.val)
        (horizontal j.val * right j.val * (horizontal (j.val+1))⁻¹ * (left j.val)⁻¹) := by
  let factor := fun j : ℕ => oriented false (prefix left j)
    (horizontal j * right j * (horizontal (j+1))⁻¹ * (left j)⁻¹)
  change stackedContour horizontal right left height = word height fun j => factor j.val
  rw [word_prefix]
  induction height with
  | zero => simp [stackedContour,prefix]
  | succ k h =>
    change stackedContour horizontal right left (k+1) = prefix factor k * factor k
    rw [← h]
    simp only [stackedContour,prefix,factor,oriented,Bool.false_eq_true,↓reduceIte]
    group

theorem prefix_continuous {G X : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace X] (f : X → ℕ → G) (hf : ∀ j, Continuous fun x => f x j) (k : ℕ) :
    Continuous (fun x => prefix (f x) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k h => exact h.mul (hf k)

theorem stripSite_add {l : ℕ+} (x z : Site l) (a : Axis) (k : ℕ) :
    stripSite (x+z) a k = stripSite x a k + z := by
  induction k with
  | zero => rfl
  | succ k h =>
    simp only [stripSite,h]
    abel

def rectangle {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (width height : ℕ) (U : Configuration g l) : g.image :=
  let base := fun j => stripSite x d.val.2 j
  let horizontal := fun j => prefix (stripBottom (base j) d U) width
  let right := fun j => stripSide (base j) d U width
  let left := fun j => stripSide (base j) d U 0
  stackedContour horizontal right left height

theorem rectangle_stack {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (w h : ℕ) (U : Configuration g l) :
    rectangle x d w h U = word h (fun j =>
      oriented false (prefix (fun k => stripSide (stripSite x d.val.2 k) d U 0) j.val)
        (stripBoundary (stripSite x d.val.2 j.val) d w U)) := by
  let base := fun j => stripSite x d.val.2 j
  have seam (j : ℕ) : stripBottom (base (j+1)) d U = stripTop (base j) d U := by
    funext k
    change U (stripSite (base j+Pi.single d.val.2 1) d.val.1 k,d.val.1) =
          U (stripSite (base j) d.val.1 k+Pi.single d.val.2 1,d.val.1)
    rw [stripSite_add]
  unfold rectangle
  rw [stack_stokes]
  apply congrArg (word h)
  funext j
  change oriented false _ (prefix (stripBottom (base j.val) d U) w * _ *
    (prefix (stripBottom (base (j.val+1)) d U) w)⁻¹ * _) = _
  rw [seam]
  rfl

theorem rectangle_action_pathwise {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (w h : ℕ) (U : Configuration g l) :
    action (rectangle x d w h U) ≤ (h:ℝ)*∑ j : Fin h, action (stripBoundary (stripSite x d.val.2 j.val) d w U) := by
  rw [rectangle_stack]
  exact (action_word h _).trans_eq (by simp only [action_oriented])

theorem rectangle_action_mean {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (w h : ℕ) :
    (∫ U, action (rectangle x d w h U) ∂wilsonLaw g l β haar) ≤
      6*((w:ℝ)*(h:ℝ))^2*averageAction l β haar := by
  have : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) := by
    change SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ)
    infer_instance
  have : SecondCountableTopology (UnitaryRepresentation g.n) := TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology g.image := TopologicalSpace.Subtype.secondCountableTopology _
  have := WilsonHaar.compact_image g
  let μ := wilsonLaw g l β haar
  have : IsProbabilityMeasure μ := WilsonNormalization.law_probability β haar
  let base := fun j => stripSite x d.val.2 j
  have cb (j k : ℕ) : Continuous fun U : Configuration g l => prefix (stripBottom (base j) d U) k :=
    prefix_continuous _ (fun _ => continuous_apply _) _
  have ct (j k : ℕ) : Continuous fun U : Configuration g l => prefix (stripTop (base j) d U) k :=
    prefix_continuous _ (fun _ => continuous_apply _) _
  have cside (j k : ℕ) : Continuous fun U : Configuration g l => stripSide (base j) d U k := continuous_apply _
  have cs (j : ℕ) : Continuous fun U : Configuration g l => stripBoundary (base j) d w U :=
    (((cb j w).mul (cside j w)).mul (ct j w).inv).mul (cside j 0).inv
  have istrip (j : Fin h) : Integrable (fun U => action (stripBoundary (base j.val) d w U)) μ :=
    ((action_continuous g).comp (cs j.val)).integrable_of_hasCompactSupport isClosed_closure.isCompact
  have right : Continuous (fun U : Configuration g l => prefix (fun j => stripSide (base j) d U w) h) :=
    prefix_continuous _ (fun j => cside j w) _
  have left : Continuous (fun U : Configuration g l => prefix (fun j => stripSide (base j) d U 0) h) :=
    prefix_continuous _ (fun j => cside j 0) _
  have cr : Continuous (rectangle x d w h) := (((cb 0 w).mul right).mul (cb h w).inv).mul left.inv
  have ir : Integrable (fun U => action (rectangle x d w h U)) μ :=
    ((action_continuous g).comp cr).integrable_of_hasCompactSupport isClosed_closure.isCompact
  calc
    _ ≤ ∫ U, (h:ℝ) * ∑ j : Fin h, action (stripBoundary (base j.val) d w U) ∂μ :=
      integral_mono ir ((integrable_finsetSum _ fun j _ => istrip j).const_mul _)
        (rectangle_action_pathwise x d w h)
    _ = (h:ℝ)*∑ j : Fin h, ∫ U, action (stripBoundary (base j.val) d w U) ∂μ := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => istrip j)]
    _ ≤ (h:ℝ)*∑ _ : Fin h, 6*(w:ℝ)^2*averageAction l β haar :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ => strip_boundary_action haar β l (base j.val) d w) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem rectangle_frobenius_moment {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (w h : ℕ) :
    (∫ U, length (rectangle x d w h U)^2 ∂wilsonLaw g l β haar) ≤
      12*((g.n+1:ℕ):ℝ)*(((w:ℝ)*(h:ℝ))^2*averageAction l β haar) := by
  simp_rw [length_sq]
  rw [integral_const_mul]
  calc
    _ ≤ (2*((g.n+1:ℕ):ℝ))*(6*((w:ℝ)*(h:ℝ))^2*averageAction l β haar) :=
      mul_le_mul_of_nonneg_left (rectangle_action_mean haar β l x d w h) (by positivity)
    _ = _ := by ring

theorem rectangle_mean_square_vanishes {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℕ → ℝ) (l : ℕ → ℕ+) (x : (n : ℕ) → Site (l n)) (d : ℕ → Directions)
    (w h : ℕ → ℕ)
    (budget : Filter.Tendsto (fun n => ((w n:ℝ)*(h n:ℝ))^2*averageAction (l n) (β n) haar)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ U, length (rectangle (x n) (d n) (w n) (h n) U)^2
      ∂wilsonLaw g (l n) (β n) haar) Filter.atTop (nhds 0) := by
  exact squeeze_zero (fun n => integral_nonneg (fun _ => sq_nonneg _))
    (fun n => rectangle_frobenius_moment haar (β n) (l n) (x n) (d n) (w n) (h n))
    (by simpa only [mul_zero] using budget.const_mul (12*((g.n+1:ℕ):ℝ)))

end W9061591.WilsonOrdered
end
