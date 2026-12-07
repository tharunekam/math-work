import IntegralAnchorReal
import GramChart

namespace Erdos132.IntegralAnchorGeometry

open Erdos132.IntegralAnchor (Coeff Point Datum value)
open Erdos132.FieldTrilateration (Form distance norm difference gramDet row det reconstruct reconstruct_actual)

noncomputable def point (β : ℝ) (z : Point) : ℝ × ℝ := (value β z.1,value β z.2)

noncomputable def metric (d : Datum) (β : ℝ) : Form ℝ :=
  ⟨(d.distanceScale:ℝ)*value β d.metricXX,
    (d.distanceScale:ℝ)*value β d.metricXY,(d.distanceScale:ℝ)*value β d.metricYY⟩

/-- Integer-template distances and real Gram-form distances agree even
when conjugation changes the sign of the chosen real generator. -/
theorem distance_value (d : Datum) {β : ℝ} (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (p q : Point) : value β (Erdos132.IntegralAnchor.distance d p q) =
      distance (metric d β) (point β p) (point β q) := by
  simp only [Erdos132.IntegralAnchor.distance,Erdos132.IntegralAnchor.pointMinus,
    Erdos132.IntegralAnchor.value_scale,Erdos132.IntegralAnchor.value_plus,
    Erdos132.IntegralAnchor.value_multiply d shape,Erdos132.IntegralAnchor.value_minus,
    point,metric,distance,Erdos132.FieldTrilateration.norm,difference,Int.cast_ofNat]
  ring

noncomputable def shift (p q : ℝ × ℝ) : ℝ × ℝ := (p.1+q.1,p.2+q.2)
noncomputable def combine (o u v w z : ℝ × ℝ) : ℝ × ℝ :=
  (o.1+u.1-v.1+w.1-z.1,o.2+u.2-v.2+w.2-z.2)

noncomputable def gap (g : Form ℝ) (a b p : ℝ × ℝ) : ℝ := distance g p a-distance g p b

/-- The difference of two squared distances is affine in the variable site. -/
theorem gap_combine (g : Form ℝ) (a b o u v w z : ℝ × ℝ) :
    gap g a b (combine o u v w z) =
      gap g a b (shift o u) - gap g a b (shift o v) +
      gap g a b (shift o w) - gap g a b (shift o z) + gap g a b o := by
  simp only [gap,combine,shift,distance,Erdos132.FieldTrilateration.norm,difference]
  ring

theorem same_reconstruction {g : Form ℝ} {a b c p : ℝ × ℝ} {r s t : ℝ}
    (indep : det (row g a b) (row g a c)≠0)
    (first : gap g a b p=r-s) (second : gap g a c p=r-t) :
    reconstruct g a b c r s t = p := by
  have same : reconstruct g a b c r s t =
      reconstruct g a b c (distance g p a) (distance g p b) (distance g p c) := by
    simp only [reconstruct,Erdos132.FieldTrilateration.rhs,add_sub_assoc,←first,←second,gap]
  exact same.trans (reconstruct_actual two_ne_zero g p a b c indep)

theorem generated_eq {ι : Type*} (g : Form ℝ) (a b c o : ℝ × ℝ)
    (U V : ι → ℝ × ℝ) (L : ι → ℝ) (i j h : ι)
    (indep : det (row g a b) (row g a c)≠0)
    (ca : gap g a b o=0) (cb : gap g a c o=0)
    (left : ∀ v, gap g a b (shift o (U v))=L v ∧ gap g a c (shift o (U v))=0)
    (right : ∀ v,gap g a b (shift o (V v))=0 ∧ gap g a c (shift o (V v))=L v) :
    reconstruct g a b c (L i) (L j) (L h) = combine o (U i) (U j) (V i) (V h) := by
  apply same_reconstruction indep
  · rw [gap_combine,(left i).1,(left j).1,(right i).1,(right h).1,ca]
    ring
  · rw [gap_combine,(left i).2,(left j).2,(right i).2,(right h).2,cb]
    ring

theorem center_eq (g : Form ℝ) (a b c o : ℝ × ℝ)
    (indep : det (row g a b) (row g a c)≠0)
    (ca : gap g a b o=0) (cb : gap g a c o=0) : reconstruct g a b c 0 0 0=o :=
  same_reconstruction indep (by simpa only [sub_zero] using ca) (by simpa only [sub_zero] using cb)

end Erdos132.IntegralAnchorGeometry
#print axioms Erdos132.IntegralAnchorGeometry.distance_value
#print axioms Erdos132.IntegralAnchorGeometry.generated_eq
#print axioms Erdos132.IntegralAnchorGeometry.center_eq
