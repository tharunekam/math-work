import PlanarGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.LengthProjection
open Erdos132.PlanarGram (Plane sqDist sqDist_coords)

noncomputable def coordX (a b p : Plane) : ℝ :=
  ((p 0-a 0)*(b 0-a 0)+(p 1-a 1)*(b 1-a 1))/sqDist a b

noncomputable def coordY (a b p : Plane) : ℝ :=
  ((b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0))/sqDist a b

theorem metric_identity (a b p q : Plane) (h : sqDist a b ≠ 0) :
    (coordX a b p-coordX a b q)^2+(coordY a b p-coordY a b q)^2 =
      sqDist p q / sqDist a b := by
  simp only [coordX,coordY,sqDist_coords] at h ⊢
  field_simp [h] <;> ring

/-- Any ordered base pair determines normalized Cartesian coordinates. Reflection
in its axis chooses the nonnegative height of a designated pivot without
restricting any other point. -/
theorem actual_chart {ι : Type} (p : ι → Plane) (left right pivot : ι)
    (nonzero : sqDist (p left) (p right) ≠ 0) :
    ∃ X Y : ι → ℝ, X left=0 ∧ Y left=0 ∧ X right=1 ∧ Y right=0 ∧
      0 ≤ Y pivot ∧ ∀ i j, (X i-X j)^2 + (Y i-Y j)^2 =
        sqDist (p i) (p j) / sqDist (p left) (p right) := by
  let X := fun i => coordX (p left) (p right) (p i)
  let Z := fun i => coordY (p left) (p right) (p i)
  let s : ℝ := if Z pivot < 0 then -1 else 1
  refine ⟨X,fun i=>s*Z i,?_,?_,?_,?_,?_,?_⟩
  · simp [X,coordX]
  · simp [Z,coordY]
  · change _ / sqDist (p left) (p right) = 1
    apply (div_eq_iff nonzero).mpr
    rw [sqDist_coords]
    ring
  · simp [Z,coordY,mul_comm]
  · by_cases h : Z pivot < 0
    · simp [s,h,le_of_lt h]
    · simp [s,h,le_of_not_gt h]
  · intro i j
    have metric := metric_identity (p left) (p right) (p i) (p j) nonzero
    change (X i-X j)^2+(Z i-Z j)^2=_ at metric
    by_cases h : Z pivot < 0
    · simp only [s,if_pos h,neg_one_mul]
      linear_combination metric
    · simpa only [s,if_neg h,one_mul] using metric

/-- Polarization recovers all coordinates for interval checking from the
normalized squared-distance table. -/
theorem formulas {ι : Type} (X Y : ι → ℝ) (D : ι → ι → ℝ)
    (o e k : ι) (xo : X o=0) (yo : Y o=0) (xe : X e=1) (ye : Y e=0)
    (ky : 0≤Y k) (metric : ∀ i j, (X i-X j)^2+(Y i-Y j)^2=D i j) :
    (∀ i, X i=(1+D o i-D e i)/2) ∧
    (∀ i, (Y i)^2=D o i-(X i)^2) ∧
    (0<D o k-(X k)^2 →
      ∀ i, Y i=((D o k+D o i-D k i)/2-X k*X i)/Real.sqrt (D o k-(X k)^2)) := by
  have norms (i : ι) : (X i)^2+(Y i)^2=D o i := by
    have h := metric o i
    rw [xo,yo] at h
    linear_combination h
  have heights (i : ι) : (Y i)^2=D o i-(X i)^2 := by linarith only [norms i]
  refine ⟨?_,heights,?_⟩
  · intro i
    have atOne := metric e i
    rw [xe,ye] at atOne
    nlinarith only [norms i,atOne]
  · intro hk i
    have root : Real.sqrt (D o k-(X k)^2)=Y k := by
      rw [←heights k,Real.sqrt_sq ky]
    rw [root]
    have nz : Y k ≠ 0 := by
      intro z
      rw [←heights k,z] at hk
      norm_num at hk
    apply (eq_div_iff nz).mpr
    nlinarith only [norms k,norms i,metric k i]

end Erdos132.LengthProjection
#print axioms Erdos132.LengthProjection.actual_chart
#print axioms Erdos132.LengthProjection.formulas
