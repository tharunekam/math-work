import GramChart

namespace Erdos132.ScaledCoreChart

open Erdos132.FieldTrilateration (Form gramDet mapForm mapPoint)
open Erdos132.GramChart (solve chart physicalForm polar)
open Erdos132.PlanarGram (Plane sqDist)

variable {K L I : Type*} [Field K] [Field L]

def scale (h : K) (g : Form K) : Form K := ⟨h*g.xx,h*g.xy,h*g.yy⟩

theorem determinant (h : K) (g : Form K) : gramDet (scale h g)=h^2*gramDet g := by
  simp only [scale,gramDet]
  ring

/-- Simultaneous scaling of all squared distances preserves Gram coordinates. -/
theorem scale_solve {h : K} (nonzero : h≠0) (g : Form K) (U V : K) :
    solve (scale h g) (h*U) (h*V)=solve g U V := by
  by_cases singular : gramDet g=0
  · simp [solve,determinant,singular]
  · have nonsing : gramDet (scale h g)≠0 := by
      rw [determinant]
      exact mul_ne_zero (pow_ne_zero _ nonzero) singular
    apply Prod.ext
    · apply (div_eq_div_iff nonsing singular).mpr
      rw [determinant]
      simp only [scale]
      ring
    · apply (div_eq_div_iff nonsing singular).mpr
      rw [determinant]
      simp only [scale]
      ring

/-- Polarization of a supplied squared-distance matrix, including its diagonal. -/
def polarMatrix (D : I → I → K) (o i j : I) : K := (D o i+D o j-D i j)/2

def metric (D : I → I → K) (o a b : I) : Form K :=
  ⟨polarMatrix D o a a,polarMatrix D o a b,polarMatrix D o b b⟩

def coordinates (D : I → I → K) (o a b i : I) : K × K :=
  solve (metric D o a b) (polarMatrix D o a i) (polarMatrix D o b i)

theorem scaled_polar (f : K →+* ℝ) (h : ℝ) (D : I → I → K) (P : I → Plane)
    (realizes : ∀ i j, sqDist (P i) (P j)=h*f (D i j)) (o i j : I) :
    polar (P o) (P i) (P j)=h*f (polarMatrix D o i j) := by
  simp only [polar,polarMatrix,realizes,map_div₀,map_sub,map_add,map_ofNat]
  ring

theorem scaled_form (f : K →+* ℝ) (h : ℝ) (D : I → I → K) (P : I → Plane)
    (realizes : ∀ i j, sqDist (P i) (P j)=h*f (D i j)) (o a b : I) :
    physicalForm (P o) (P a) (P b)=scale h (mapForm f (metric D o a b)) := by
  simp only [physicalForm,scale,mapForm,metric,scaled_polar f h D P realizes]

/-- No Cartesian coordinates are needed for any core point. Its exact
coefficient-field coordinates are determined by its distance row, and a
physical realization may be at any nonzero common squared-distance scale. -/
theorem transfer_core (f : K →+* ℝ) (h : ℝ) (nz : h≠0) (D : I → I → K) (P : I → Plane)
    (realizes : ∀ i j, sqDist (P i) (P j)=h*f (D i j)) (o a b i : I) :
    mapPoint f (coordinates D o a b i)=chart (P o) (P a) (P b) (P i) := by
  rw [coordinates,Erdos132.GramChart.map_solve,chart,scaled_form f h D P realizes,
    scaled_polar f h D P realizes,scaled_polar f h D P realizes,scale_solve nz]

end Erdos132.ScaledCoreChart
#print axioms Erdos132.ScaledCoreChart.determinant
#print axioms Erdos132.ScaledCoreChart.scale_solve
#print axioms Erdos132.ScaledCoreChart.scaled_polar
#print axioms Erdos132.ScaledCoreChart.scaled_form
#print axioms Erdos132.ScaledCoreChart.transfer_core
