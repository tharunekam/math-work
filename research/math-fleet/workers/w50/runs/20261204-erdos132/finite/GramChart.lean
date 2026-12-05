import FieldTrilateration
import PlanarGram
import Mathlib.Tactic.FieldSimp

namespace Erdos132.GramChart

open Erdos132.PlanarGram (Plane sqDist sqDist_coords)
open Erdos132.FieldTrilateration (Form norm distance difference det gramDet mapPoint mapForm)

variable {K L : Type*} [Field K] [Field L]

def dot (u v : K × K) : K := u.1*v.1+u.2*v.2

def form (u v : K × K) : Form K := ⟨dot u u,dot u v,dot v v⟩

def vector (u v z : K × K) : K × K :=
  (z.1*u.1+z.2*v.1,z.1*u.2+z.2*v.2)

/-- The numerator uses the two scalar products against the chosen basis. -/
def solve (g : Form K) (U V : K) : K × K :=
  ((g.yy*U-g.xy*V)/gramDet g,(g.xx*V-g.xy*U)/gramDet g)

theorem frame_det (u v : K × K) : gramDet (form u v)=(det u v)^2 := by
  simp only [gramDet,form,dot,det]
  ring

theorem vector_solve (u v w : K × K) (h : gramDet (form u v)≠0) :
    vector u v (solve (form u v) (dot u w) (dot v w))=w := by
  apply Prod.ext
  · change _ / gramDet (form u v) * u.1 + _ / gramDet (form u v) * v.1=w.1
    field_simp [h]
    simp only [form,dot,gramDet]
    ring
  · change _ / gramDet (form u v) * u.2 + _ / gramDet (form u v) * v.2=w.2
    field_simp [h]
    simp only [form,dot,gramDet]
    ring

theorem metric_identity (u v p q : K × K) :
    distance (form u v) p q =
      dot (difference (vector u v p) (vector u v q)) (difference (vector u v p) (vector u v q)) := by
  simp only [distance,FieldTrilateration.norm,form,dot,difference,vector]
  ring

theorem map_solve (f : K →+* L) (g : Form K) (U V : K) :
    mapPoint f (solve g U V)=solve (mapForm f g) (f U) (f V) := by
  apply Prod.ext <;> simp [mapPoint,solve,mapForm,gramDet]

noncomputable def offset (o p : Plane) : ℝ × ℝ := (p 0-o 0,p 1-o 1)

/-- Polarization computed from the three squared distances, including diagonal entries. -/
noncomputable def polar (o p q : Plane) : ℝ := (sqDist o p+sqDist o q-sqDist p q)/2

theorem polar_eq (o p q : Plane) : polar o p q=dot (offset o p) (offset o q) := by
  simp only [polar,sqDist_coords,dot,offset]
  ring

noncomputable def physicalForm (o a b : Plane) : Form ℝ :=
  ⟨polar o a a,polar o a b,polar o b b⟩

theorem physical_form_eq (o a b : Plane) :
    physicalForm o a b=form (offset o a) (offset o b) := by
  simp only [physicalForm,form,polar_eq]

noncomputable def chart (o a b p : Plane) : ℝ × ℝ :=
  solve (physicalForm o a b) (polar o a p) (polar o b p)

theorem chart_vector (o a b p : Plane) (h : gramDet (physicalForm o a b)≠0) :
    vector (offset o a) (offset o b) (chart o a b p)=offset o p := by
  rw [physical_form_eq] at h
  simpa only [chart,physical_form_eq,polar_eq] using
    vector_solve (offset o a) (offset o b) (offset o p) h

/-- The Gram coordinates used by the algebraic orbit search reproduce every
physical squared distance, even for a point outside the original core. -/
theorem chart_distance (o a b p q : Plane) (h : gramDet (physicalForm o a b)≠0) :
    distance (physicalForm o a b) (chart o a b p) (chart o a b q)=sqDist p q := by
  rw [physical_form_eq,metric_identity,chart_vector o a b p h,chart_vector o a b q h]
  simp only [dot,difference,offset,sqDist_coords]
  ring

/-- A field embedding carrying the Gram entries and the two polarized entries
to their physical values also carries the finite search's coordinates to the physical chart. -/
theorem transfer (f : K →+* ℝ) (g : Form K) (U V : K) (o a b p : Plane)
    (metric : mapForm f g=physicalForm o a b)
    (first : f U=polar o a p) (second : f V=polar o b p) :
    mapPoint f (solve g U V)=chart o a b p := by
  rw [map_solve,metric,first,second]
  rfl

end Erdos132.GramChart
#print axioms Erdos132.GramChart.frame_det
#print axioms Erdos132.GramChart.vector_solve
#print axioms Erdos132.GramChart.metric_identity
#print axioms Erdos132.GramChart.map_solve
#print axioms Erdos132.GramChart.polar_eq
#print axioms Erdos132.GramChart.physical_form_eq
#print axioms Erdos132.GramChart.chart_vector
#print axioms Erdos132.GramChart.chart_distance
#print axioms Erdos132.GramChart.transfer
