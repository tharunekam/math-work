import WilsonWord
import Mathlib.Tactic

noncomputable section
namespace W9061591.WilsonOrdered
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills

/-- Ordered path from edge zero up to the edge immediately before n. -/
def «prefix» {G : Type*} [Monoid G] (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => «prefix» f n*f n

private theorem prefix_first {G : Type*} [Monoid G] (f : ℕ → G) (m : ℕ) :
    «prefix» f (m+1) = f 0*«prefix» (fun n => f (n+1)) m := by
  induction m with
  | zero => simp [«prefix»]
  | succ m h =>
    change «prefix» f (m+1)*f (m+1) = f 0*(«prefix» (fun n => f (n+1)) m * f (m+1))
    rw [h,mul_assoc]

theorem word_prefix {G : Type*} [Monoid G] (f : ℕ → G) (m : ℕ) :
    word m (fun i => f i.val) = «prefix» f m := by
  induction m generalizing f with
  | zero => rfl
  | succ m h =>
    rw [word,prefix_first]
    exact congrArg (fun k => f 0*k) (h (fun i => f (i+1)))

def strip {G : Type*} [Group G] (bottom top side : ℕ → G) (m : ℕ) : G :=
  «prefix» bottom m * side m * («prefix» top m)⁻¹ * (side 0)⁻¹

def stripCell {G : Type*} [Group G] (bottom top side : ℕ → G) (i : ℕ) : G :=
  bottom i * (side (i+1) * ((top i)⁻¹ * (side i)⁻¹))

def stripTransport {G : Type*} [Group G] (top side : ℕ → G) (i : ℕ) : G :=
  side 0 * «prefix» top i * (side i)⁻¹

theorem strip_stokes {G : Type*} [Group G] (bottom top side : ℕ → G) (m : ℕ) :
    strip bottom top side m = word m (fun i => oriented false
      (stripTransport top side i.val) (stripCell bottom top side i.val)) := by
  rw [word_prefix (fun k => oriented false (stripTransport top side k) (stripCell bottom top side k)) m]
  induction m with
  | zero => simp [strip,«prefix»]
  | succ m h =>
    change strip bottom top side (m+1) = «prefix» _ m * oriented false _ _
    rw [← h]
    simp only [strip,stripTransport,stripCell,oriented,Bool.false_eq_true,↓reduceIte,«prefix»]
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

def stackedContour {G : Type*} [Group G] (horizontal right left : ℕ → G) (height : ℕ) : G :=
  horizontal 0 * «prefix» right height * (horizontal height)⁻¹ * («prefix» left height)⁻¹

theorem stack_stokes {G : Type*} [Group G] (horizontal right left : ℕ → G) (height : ℕ) :
    stackedContour horizontal right left height = word height fun j =>
      oriented false («prefix» left j.val)
        (horizontal j.val * right j.val * (horizontal (j.val+1))⁻¹ * (left j.val)⁻¹) := by
  let factor := fun j : ℕ => oriented false («prefix» left j)
    (horizontal j * right j * (horizontal (j+1))⁻¹ * (left j)⁻¹)
  change stackedContour horizontal right left height = word height fun j => factor j.val
  rw [word_prefix]
  induction height with
  | zero => simp [stackedContour,«prefix»]
  | succ k h =>
    change stackedContour horizontal right left (k+1) = «prefix» factor k * factor k
    rw [← h]
    simp only [stackedContour,«prefix»,factor,oriented,Bool.false_eq_true,↓reduceIte]
    group

theorem prefix_continuous {G X : Type*} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
    [TopologicalSpace X] (f : X → ℕ → G) (hf : ∀ j, Continuous fun x => f x j) (k : ℕ) :
    Continuous (fun x => «prefix» (f x) k) := by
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
  let horizontal := fun j => «prefix» (stripBottom (base j) d U) width
  let right := fun j => stripSide (base j) d U width
  let left := fun j => stripSide (base j) d U 0
  stackedContour horizontal right left height

theorem rectangle_stack {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (w h : ℕ) (U : Configuration g l) :
    rectangle x d w h U = word h (fun j =>
      oriented false («prefix» (fun k => stripSide (stripSite x d.val.2 k) d U 0) j.val)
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
  change oriented false _ («prefix» (stripBottom (base j.val) d U) w * _ *
    («prefix» (stripBottom (base (j.val+1)) d U) w)⁻¹ * _) = _
  rw [seam]
  rfl

end W9061591.WilsonOrdered
end
