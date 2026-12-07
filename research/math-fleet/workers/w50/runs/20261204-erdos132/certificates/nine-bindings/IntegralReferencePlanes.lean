import PlanarModelTransfer
import IntegralAnchorGeometry
import IntegralAnchorFrame
import IntegralReference

namespace Erdos132.PlanarModelTransfer

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTrilateration (Form distance norm difference gramDet)

theorem distance_scaleForm (s : ℝ) (g : Form ℝ) (p q : ℝ × ℝ) :
    distance (scaleForm s g) p q = s*distance g p q := by
  simp only [distance,Erdos132.FieldTrilateration.norm,difference,scaleForm]
  ring

theorem distance_stretch (t : ℝ) (g : Form ℝ) (p q : ℝ × ℝ) :
    distance g (stretch t p) (stretch t q)=t^2*distance g p q := by
  simp only [distance,Erdos132.FieldTrilateration.norm,difference,stretch]
  ring

theorem det_scaleForm (s : ℝ) (g : Form ℝ) : gramDet (scaleForm s g)=s^2*gramDet g := by
  simp only [gramDet,scaleForm]
  ring

theorem scaled_basis {ι : Type*} (q : ι → ℝ × ℝ) (p : ι → Plane) (a b c : ι)
    (g : Form ℝ) (D : ℝ) (den : D≠0) (regular : gramDet g≠0)
    (oa : q a=(0,0)) (ob : q b=(D,0)) (oc : q c=(0,D))
    (h : ∀ i j,distance g (q i) (q j)=sqDist (p i) (p j)) :
    ∃ X : Plane → ℝ × ℝ, (∀ i,X (p i)=q i) ∧
      ∀ x y,distance g (X x) (X y)=sqDist x y := by
  let q' := fun i => stretch D⁻¹ (q i)
  let g' := scaleForm (D^2) g
  have reg : gramDet g'≠0 := by
    rw [show g'=scaleForm (D^2) g from rfl,det_scaleForm]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ den)) regular
  have a0 : q' a=(0,0) := by simp [q',stretch,oa]
  have b0 : q' b=(1,0) := by simp [q',stretch,ob,den]
  have c0 : q' c=(0,1) := by simp [q',stretch,oc,den]
  have same (i j : ι) : distance g' (q' i) (q' j)=sqDist (p i) (p j) := by
    change distance (scaleForm (D^2) g) (stretch D⁻¹ (q i)) (stretch D⁻¹ (q j))=sqDist (p i) (p j)
    rw [distance_scaled,h]
    field_simp [den]
  obtain ⟨X,hX,hmetric⟩ := transfer q' p a b c g' reg a0 b0 c0 same
  refine ⟨fun z => stretch D (X z),?_,?_⟩
  · intro i
    rw [hX]
    apply Prod.ext <;> simp [q',stretch,←mul_assoc,den]
  · intro x y
    rw [distance_stretch,←distance_scaleForm]
    exact hmetric x y

end Erdos132.PlanarModelTransfer

namespace Erdos132.IntegralReference

open Erdos132.IntegralAnchor (Datum value multiply value_multiply value_injective pin)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTrilateration (distance gramDet)
open Erdos132.IntegralAnchorGeometry (point metric distance_value)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm det_scaleForm scaled_basis)

theorem gram_regular (d : Datum) (c : Pins) (correct : c.correct d=true)
    {β : ℝ} (irr : Irrational β) (shape : β^2=(d.trace:ℝ)*β+d.constant) :
    gramDet (metric d β)≠0 := by
  have info : (0<c.denominator ∧ c.a<9 ∧ c.b<9 ∧ d.distanceScale≠0) ∧
      d.sites[0]?=some origin ∧ d.sites[c.a]?=some ((c.denominator,0),(0,0)) ∧
      d.sites[c.b]?=some ((0,0),(c.denominator,0)) ∧
      multiply d d.metricXX d.metricYY ≠ multiply d d.metricXY d.metricXY := by
    simpa [Pins.correct,and_assoc] using correct
  obtain ⟨⟨positive,ha,hb,snon⟩,at0,atA,atB,diff⟩ := info
  have scalar : (d.distanceScale:ℝ)≠0 := by exact_mod_cast snon
  have raw : value β d.metricXX * value β d.metricYY ≠ value β d.metricXY * value β d.metricXY := by
    rw [←value_multiply d shape,←value_multiply d shape]
    exact (value_injective irr).ne diff
  have regular : gramDet (metric d β)≠0 := by
    have eq : gramDet (metric d β)=(d.distanceScale:ℝ)^2*
        (value β d.metricXX*value β d.metricYY-value β d.metricXY*value β d.metricXY) := by
      simp only [gramDet,metric]
      ring
    rw [eq]
    exact mul_ne_zero (pow_ne_zero _ scalar) (sub_ne_zero.mpr raw)
  exact regular

/-- Every point of the original Euclidean plane receives real coordinates
in the exact printed chart. The hypothesis `old` is solely the old distance
matrix, including its common physical scale. -/
theorem model_coordinates (d : Datum) (c : Pins) (correct : c.correct d=true)
    {β unitScale : ℝ} (irr : Irrational β) (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (scale : unitScale≠0) (p : Fin 9 → Plane)
    (old : ∀ i j : Fin 9,unitScale*value β (Erdos132.IntegralAnchor.distance d
      (pin d i.val) (pin d j.val))=sqDist (p i) (p j)) :
    ∃ X : Plane → ℝ × ℝ, (∀ i : Fin 9,X (p i)=point β (pin d i.val)) ∧
      ∀ x y,distance (scaleForm unitScale (metric d β)) (X x) (X y)=sqDist x y := by
  have info : (0<c.denominator ∧ c.a<9 ∧ c.b<9 ∧ d.distanceScale≠0) ∧
      d.sites[0]?=some origin ∧ d.sites[c.a]?=some ((c.denominator,0),(0,0)) ∧
      d.sites[c.b]?=some ((0,0),(c.denominator,0)) ∧
      multiply d d.metricXX d.metricYY ≠ multiply d d.metricXY d.metricXY := by
    simpa [Pins.correct,and_assoc] using correct
  obtain ⟨⟨positive,ha,hb,snon⟩,at0,atA,atB,diff⟩ := info
  have regular := gram_regular d c correct irr shape
  let q := fun i : Fin 9 => point β (pin d i.val)
  apply scaled_basis q p (0 : Fin 9) ⟨c.a,ha⟩ ⟨c.b,hb⟩ (scaleForm unitScale (metric d β))
    (c.denominator:ℝ) (by exact_mod_cast positive.ne')
  · rw [det_scaleForm]
    exact mul_ne_zero (pow_ne_zero _ scale) regular
  · simp [q,pin,List.getD_eq_getElem?_getD,at0,point,origin,value]
  · simp [q,pin,List.getD_eq_getElem?_getD,atA,point,value]
  · simp [q,pin,List.getD_eq_getElem?_getD,atB,point,value]
  · intro i j
    rw [distance_scaleForm]
    simpa only [q,←distance_value d shape] using old i j

end Erdos132.IntegralReference
#print axioms Erdos132.PlanarModelTransfer.scaled_basis
#print axioms Erdos132.IntegralReference.gram_regular
#print axioms Erdos132.IntegralReference.model_coordinates
