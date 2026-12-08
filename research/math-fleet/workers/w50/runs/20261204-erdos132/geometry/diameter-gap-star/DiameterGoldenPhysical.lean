import PlanarGram
import Mathlib.Tactic

namespace Erdos132.DiameterGap
open Erdos132.PlanarGram

/-- Four specified sites in their order along an induced diameter path. -/
structure DiameterPath (a b c e : Plane) (D d : ℝ) : Prop where
  first : sqDist a b=D^2
  middle : sqDist b c=D^2
  last : sqDist c e=D^2
  shortLeft : sqDist a c≤d^2
  shortRight : sqDist b e≤d^2
  shortEnds : sqDist a e≤d^2

private noncomputable def directedProjection (a b c e : Plane) : ℝ :=
  (c 0-b 0)*(a 0-e 0)+(c 1-b 1)*(a 1-e 1)

private noncomputable def residual (a b c e : Plane) (D d : ℝ) : ℝ :=
  (D*(a 0-e 0)-d*(c 0-b 0))^2 + (D*(a 1-e 1)-d*(c 1-b 1))^2

private theorem four_terms (a b c e : Plane) :
    2*directedProjection a b c e = sqDist a b - sqDist a c + sqDist c e - sqDist b e := by
  simp only [directedProjection,sqDist_coords]
  ring

private theorem residual_identity (a b c e : Plane) (D d : ℝ) :
    residual a b c e D d = D^2*sqDist a e - 2*D*d*directedProjection a b c e + d^2*sqDist b c := by
  simp only [residual,directedProjection,sqDist_coords]
  ring

private theorem projection_lower {a b c e : Plane} {D d : ℝ} (h : DiameterPath a b c e D d) :
    D^2-d^2 ≤ directedProjection a b c e := by
  linarith only [four_terms a b c e,h.first,h.last,h.shortLeft,h.shortRight]

private theorem residual_nonneg (a b c e : Plane) (D d : ℝ) : 0≤residual a b c e D d :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem residual_upper {a b c e : Plane} {D d : ℝ} (h : DiameterPath a b c e D d) :
    residual a b c e D d ≤ 2*D*d*(D*d-directedProjection a b c e) := by
  rw [residual_identity,h.middle]
  nlinarith only [mul_le_mul_of_nonneg_left h.shortEnds (sq_nonneg D)]

private theorem projection_upper {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) : directedProjection a b c e ≤ D*d := by
  by_contra! larger
  have negative := mul_neg_of_pos_of_neg (show 0<2*D*d by positivity) (sub_neg.mpr larger)
  linarith only [residual_nonneg a b c e D d,residual_upper h,negative]

/-- The induced diameter path inequality directly in actual squared Euclidean distance. -/
theorem diameter_path_golden_bound {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) : D^2 ≤ d^2+D*d := by
  linarith only [projection_lower h,projection_upper Dpos dpos h]

private theorem equality_data {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) (threshold : D^2=d^2+D*d) :
    directedProjection a b c e=D*d ∧ residual a b c e D d=0 := by
  have exactProjection : directedProjection a b c e=D*d :=
    le_antisymm (projection_upper Dpos dpos h) (by linarith only [projection_lower h,threshold])
  have upper := residual_upper h
  rw [exactProjection,sub_self,mul_zero] at upper
  exact ⟨exactProjection,le_antisymm upper (residual_nonneg a b c e D d)⟩

/-- All three short distances of a threshold path realize exactly the second distance. -/
theorem golden_path_short_equalities {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) (threshold : D^2=d^2+D*d) :
    sqDist a c=d^2 ∧ sqDist b e=d^2 ∧ sqDist a e=d^2 := by
  obtain ⟨project,vanish⟩ := equality_data Dpos dpos h threshold
  have sum : sqDist a c+sqDist b e=2*d^2 := by
    linarith only [four_terms a b c e,h.first,h.last,threshold,project]
  have norm := residual_identity a b c e D d
  rw [vanish,project,h.middle] at norm
  have product : D^2*(sqDist a e-d^2)=0 := by nlinarith only [norm]
  exact ⟨by linarith only [sum,h.shortLeft,h.shortRight],by linarith only [sum,h.shortLeft,h.shortRight],
    sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (pow_ne_zero _ Dpos.ne'))⟩

/-- At equality the end displacement is the prescribed positive multiple of the middle edge. -/
theorem golden_directed_coordinates {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) (threshold : D^2=d^2+D*d) :
    ∀ i : Fin 2, D*(a i-e i)=d*(c i-b i) := by
  have zero := (equality_data Dpos dpos h threshold).2
  unfold residual at zero
  let x := D*(a 0-e 0)-d*(c 0-b 0)
  let y := D*(a 1-e 1)-d*(c 1-b 1)
  change x^2+y^2=0 at zero
  have xx : x*x=0 := by nlinarith only [zero,sq_nonneg x,sq_nonneg y]
  have yy : y*y=0 := by nlinarith only [zero,sq_nonneg x,sq_nonneg y]
  have x0 : x=0 := (mul_eq_zero.mp xx).elim id id
  have y0 : y=0 := (mul_eq_zero.mp yy).elim id id
  intro i
  fin_cases i
  · exact sub_eq_zero.mp x0
  · exact sub_eq_zero.mp y0

/-- The actual fourth point of the labeled three-site path, in the original coordinates. -/
theorem golden_fourth_formula {a b c e : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (h : DiameterPath a b c e D d) (threshold : D^2=d^2+D*d) :
    e = a - (d/D) • (c-b) := by
  apply PiLp.ext
  intro i
  change e i=a i-(d/D)*(c i-b i)
  have directed := golden_directed_coordinates Dpos dpos h threshold i
  have ratio : (d/D)*(c i-b i) = a i-e i := by
    calc (d/D)*(c i-b i) = (d*(c i-b i))/D := by ring
         _ = a i-e i := (div_eq_iff Dpos.ne').mpr (by linear_combination -directed)
  rw [ratio]
  ring

/-- A specified labeled first three sites have at most one fourth site at the golden threshold. -/
theorem golden_fourth_unique {a b c e f : Plane} {D d : ℝ} (Dpos : 0<D) (dpos : 0<d)
    (he : DiameterPath a b c e D d) (hf : DiameterPath a b c f D d)
    (threshold : D^2=d^2+D*d) : e=f :=
  (golden_fourth_formula Dpos dpos he threshold).trans (golden_fourth_formula Dpos dpos hf threshold).symm

end Erdos132.DiameterGap
#print axioms Erdos132.DiameterGap.diameter_path_golden_bound
#print axioms Erdos132.DiameterGap.golden_path_short_equalities
#print axioms Erdos132.DiameterGap.golden_directed_coordinates
#print axioms Erdos132.DiameterGap.golden_fourth_formula
#print axioms Erdos132.DiameterGap.golden_fourth_unique
