import WilsonSurfaceWord

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonFreeEnergy MeasureTheory
open scoped BigOperators

/-- Ordered path from edge zero up to the edge immediately before n. -/
def prefix {G : Type*} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => prefix f n*f n

private theorem prefix_first {G : Type*} [Monoid G] (f : ℕ → G) (m : ℕ) :
    prefix f (m+1) = f 0*prefix (fun n => f (n+1)) m := by
  induction m with
  | zero => simp [prefix]
  | succ m h =>
    change prefix f (m+1)*f (m+1) = f 0*(prefix (fun n => f (n+1)) m * f (m+1))
    rw [h,mul_assoc]

theorem word_prefix {G : Type*} [Monoid G] (f : ℕ → G) (m : ℕ) :
    word m (fun i => f i.val) = prefix f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m h =>
    rw [word,prefix_first]
    exact congrArg (fun k => f 0*k) (h (fun i => f (i+1)))

def strip {G : Type*} [Group G] (bottom top side : ℕ → G) (m : ℕ) : G :=
  prefix bottom m * side m * (prefix top m)⁻¹ * (side 0)⁻¹

def stripCell {G : Type*} [Group G] (bottom top side : ℕ → G) (i : ℕ) : G :=
  bottom i * (side (i+1) * ((top i)⁻¹ * (side i)⁻¹))

def stripTransport {G : Type*} [Group G] (top side : ℕ → G) (i : ℕ) : G :=
  side 0 * prefix top i * (side i)⁻¹

theorem strip_stokes {G : Type*} [Group G] (bottom top side : ℕ → G) (m : ℕ) :
    strip bottom top side m = word m (fun i => oriented false
      (stripTransport top side i.val) (stripCell bottom top side i.val)) := by
  rw [word_prefix (fun k => oriented false (stripTransport top side k) (stripCell bottom top side k)) m]
  induction m with
  | zero => simp [strip,prefix]
  | succ m h =>
    change strip bottom top side (m+1) = prefix _ m * oriented false _ _
    rw [← h]
    simp only [strip,stripTransport,stripCell,oriented,if_false,prefix]
    group

def stripSite {l : ℕ+} (x : Site l) (i : Axis) : ℕ → Site l
  | 0 => x
  | k+1 => stripSite x i k + Pi.single i 1

def stripBottom {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (U : Configuration g l) (k : ℕ) := U (stripSite x d.val.1 k,d.val.1)

def stripTop {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (U : Configuration g l) (k : ℕ) := U (stripSite x d.val.1 k+Pi.single d.val.2 1,d.val.1)

def stripSide {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (U : Configuration g l) (k : ℕ) := U (stripSite x d.val.1 k,d.val.2)

def stripBoundary {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (m : ℕ) (U : Configuration g l) : g.image :=
  strip (stripBottom x d U) (stripTop x d U) (stripSide x d U) m

theorem strip_boundary_action {g : GaugeGroup} (haar : Measure g.image) [IsProbabilityMeasure haar]
    (β : ℝ) (l : ℕ+) (x : Site l) (d : Directions) (m : ℕ) :
    (∫ U, action (stripBoundary x d m U) ∂wilsonLaw g l β haar) ≤
      6*(m:ℝ)^2*averageAction l β haar := by
  let path := fun i : Fin m => fun U : Configuration g l => stripTransport (stripTop x d U) (stripSide x d U) i.val
  have top_c (k : ℕ) : Continuous (fun U : Configuration g l => prefix (stripTop x d U) k) := by
    induction k with
    | zero => exact continuous_const
    | succ k h => exact h.mul (continuous_apply _)
  have cont (i : Fin m) : Continuous (path i) :=
    ((continuous_apply _).mul (top_c i.val)).mul (continuous_apply _).inv
  have eq (U : Configuration g l) :
      stripBoundary x d m U = surfaceWord (fun i : Fin m => stripSite x d.val.1 i.val)
        (fun _ => d) (fun _ => false) path U :=
    strip_stokes (stripBottom x d U) (stripTop x d U) (stripSide x d U) m
  simpa only [← eq] using mean_surface_action haar β l (fun i : Fin m => stripSite x d.val.1 i.val)
    (fun _ => d) (fun _ => false) path cont

end W9061591.WilsonOrdered
end
