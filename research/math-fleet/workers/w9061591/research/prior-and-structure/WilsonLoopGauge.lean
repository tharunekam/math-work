import WilsonRectangleBoundary

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy

def forward {g : GaugeGroup} {l : ℕ+} (x : Site l) (i : Axis) (k : ℕ)
    (U : Configuration g l) : g.image :=
  prefix (fun n => U (stripSite x i n,i)) k

theorem forward_transform {g : GaugeGroup} {l : ℕ+} (t : Site l → g.image)
    (U : Configuration g l) (x : Site l) (i : Axis) (k : ℕ) :
    forward x i k (WilsonGauge.transform t U) =
      t x * forward x i k U * (t (stripSite x i k))⁻¹ := by
  induction k with
  | zero => simp [forward,prefix,stripSite]
  | succ k h =>
    change forward x i k (WilsonGauge.transform t U) *
      (t (stripSite x i k) * U (stripSite x i k,i) * (t (stripSite x i (k+1)))⁻¹) =
      t x * (forward x i k U * U (stripSite x i k,i)) * (t (stripSite x i (k+1)))⁻¹
    rw [h]
    group

theorem stripSite_commute {l : ℕ+} (x : Site l) (j i : Axis) (r w : ℕ) :
    stripSite (stripSite x j r) i w = stripSite (stripSite x i w) j r := by
  induction r with
  | zero => rfl
  | succ r h =>
    change stripSite (stripSite x j r + Pi.single j 1) i w =
      stripSite (stripSite x i w) j r + Pi.single j 1
    rw [stripSite_add,h]

theorem rectangle_sides {g : GaugeGroup} {l : ℕ+} (U : Configuration g l)
    (x : Site l) (d : Directions) (w h : ℕ) :
    rectangle x d w h U =
      forward x d.val.1 w U * forward (stripSite x d.val.1 w) d.val.2 h U *
        (forward (stripSite x d.val.2 h) d.val.1 w U)⁻¹ * (forward x d.val.2 h U)⁻¹ := by
  have seam : (fun k => stripSide (stripSite x d.val.2 k) d U w) =
      (fun k => U (stripSite (stripSite x d.val.1 w) d.val.2 k,d.val.2)) := by
    funext k
    change U (stripSite (stripSite x d.val.2 k) d.val.1 w,d.val.2) = _
    rw [stripSite_commute]
  exact congrArg (fun f => forward x d.val.1 w U * prefix f h *
    (forward (stripSite x d.val.2 h) d.val.1 w U)⁻¹ * (forward x d.val.2 h U)⁻¹) seam

/-- The four endpoint factors cancel at all sites except the chosen base point. -/
theorem rectangle_transform {g : GaugeGroup} {l : ℕ+} (t : Site l → g.image)
    (U : Configuration g l) (x : Site l) (d : Directions) (w h : ℕ) :
    rectangle x d w h (WilsonGauge.transform t U) = t x * rectangle x d w h U * (t x)⁻¹ := by
  simp only [rectangle_sides,forward_transform]
  rw [stripSite_commute x d.val.1 d.val.2 w h]
  group

theorem rectangle_action_invariant {g : GaugeGroup} {l : ℕ+} (t : Site l → g.image)
    (U : Configuration g l) (x : Site l) (d : Directions) (w h : ℕ) :
    action (rectangle x d w h (WilsonGauge.transform t U)) = action (rectangle x d w h U) := by
  rw [rectangle_transform,action_conjugation]

end W9061591.WilsonOrdered
end
