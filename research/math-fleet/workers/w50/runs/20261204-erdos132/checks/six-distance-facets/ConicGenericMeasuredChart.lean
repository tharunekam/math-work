import ConicGenericFourPoints
import ConicGenericCramer
import ConicObserverPolynomialSoundness

namespace Erdos132.ConicGeneric
open Erdos132.RealRootCover (val val_add val_mul val_scale val_agree)
open Erdos132.ConicSpokes (normForm val_sub val_qp)
open Erdos132.ConicFrame (Diagram xrow yrow)

/-- The same positive sixth radius is used at each measured observer. -/
def Measures (C : Diagram) (w : Nat) (t z x y : ℝ) : Prop :=
  ∀ i,i<7 → normForm (x-val t (xrow C i)) (y-val t (yrow C i))=
    if label w i=5 then z else val t (radius C (label w i))

private theorem formula_sound (C : Diagram) (T : Chart) (t z x y : ℝ)
    (m : Measures C T.word t z x y) (u v : Nat) (hu : u<7) (hv : v<7)
    (same : (label T.word u=5 ∧ label T.word v=5) ∨
      (label T.word u<5 ∧ label T.word v<5)) :
    let f:=formula C T u v
    val t f.1*x+val t f.2.1*y=val t f.2.2 := by
  have l:=m u hu
  have r:=m v hv
  rcases same with h|h
  · rw [if_pos h.1] at l
    rw [if_pos h.2] at r
    simpa only [formula,normals,h.1,if_pos,val_add,val_scale,val_sub,val_qp,Int.cast_ofNat,first,second]
      using same_hue_line _ _ _ _ _ _ _ l r
  · have u5 : label T.word u≠5:=by omega
    have v5 : label T.word v≠5:=by omega
    rw [if_neg u5] at l
    rw [if_neg v5] at r
    have q:=measured_line _ _ _ _ _ _ _ _ l r
    simp only [formula,normals,if_neg u5,val_add,val_scale,val_sub,val_qp,Int.cast_ofNat]
    unfold first second at q
    linarith only [q]

theorem coordinates_of_chart (C : Diagram) (T : Chart) (t z x y : ℝ)
    (valid : chartOK C T=true) (measured : Measures C T.word t z x y) :
    val t T.det*x=val t T.x ∧ val t T.det*y=val t T.y := by
  obtain ⟨q,hy⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨q,hx⟩:=Bool.and_eq_true_iff.mp q
  obtain ⟨bounded,hd⟩:=Bool.and_eq_true_iff.mp q
  obtain ⟨a,b,c,same⟩:=of_decide_eq_true bounded
  have ab : (label T.word T.a=5 ∧ label T.word T.b=5) ∨
      (label T.word T.a<5 ∧ label T.word T.b<5) := by
    rcases same with h|h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  have ac : (label T.word T.a=5 ∧ label T.word T.c=5) ∨
      (label T.word T.a<5 ∧ label T.word T.c<5) := by
    rcases same with h|h
    · exact Or.inl ⟨h.1,h.2.2⟩
    · exact Or.inr ⟨h.1,h.2.2⟩
  have sys:=cramer _ _ _ _ _ _ x y (formula_sound C T t z x y measured T.a T.b a b ab)
    (formula_sound C T t z x y measured T.a T.c a c ac)
  rw [val_agree t _ _ hd,val_agree t _ _ hx,val_agree t _ _ hy]
  simpa only [val_sub,val_mul] using sys

theorem measured_new_numerator (C : Diagram) (e : Entry) (t z x y : ℝ)
    (xy : val t e.chart.det*x=val t e.chart.x ∧ val t e.chart.det*y=val t e.chart.y)
    (m : Measures C e.chart.word t z x y) (i : Nat) (hi : i<7) (newHue : label e.chart.word i=5) :
    val t (measuredNumerator C e.chart i)=(val t e.chart.det)^2*z := by
  have eq:=m i hi
  rw [if_pos newHue] at eq
  simpa only [measuredNumerator,val_qp,val_sub,val_mul] using
    scaled_spoke x y _ _ _ _ _ z xy.1 xy.2 eq

theorem survives (C : Diagram) (e : Entry) (t z x y : ℝ) (valid : entryOK C e=true)
    (det : val t e.chart.det≠0) (positive : 0<z)
    (distinct : ∀ h,h<5 → z≠val t (radius C h))
    (m : Measures C e.chart.word t z x y) : survivor e=true := by
  obtain ⟨chart,shape⟩:=Bool.and_eq_true_iff.mp valid
  have xy:=coordinates_of_chart C e.chart t z x y chart m
  cases tag : e.fate with
  | onlyOld => simp [survivor,tag]
  | candidate i => simp [survivor,tag]
  | zero i =>
    simp only [fateOK,tag,Bool.and_eq_true_iff,decide_eq_true_eq] at shape
    have actual:=measured_new_numerator C e t z x y xy m i shape.1.1 shape.1.2
    have null : val t (measuredNumerator C e.chart i)=0:=val_agree t _ _ shape.2
    exact False.elim ((mul_ne_zero (pow_ne_zero _ det) (ne_of_gt positive)) (actual.symm.trans null))
  | duplicate i h =>
    simp only [fateOK,tag,Bool.and_eq_true_iff,decide_eq_true_eq] at shape
    have actual:=measured_new_numerator C e t z x y xy m i shape.1.1 shape.1.2.1
    have old:=val_agree t _ _ shape.2
    rw [val_mul,val_mul,←pow_two] at old
    have conflict : (val t e.chart.det)^2*z=(val t e.chart.det)^2*val t (radius C h) := by
      rw [←actual,old,mul_comm]
    exact False.elim (distinct h shape.1.2.2 (mul_left_cancel₀ (pow_ne_zero _ det) conflict))

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.coordinates_of_chart
#print axioms Erdos132.ConicGeneric.measured_new_numerator
#print axioms Erdos132.ConicGeneric.survives
