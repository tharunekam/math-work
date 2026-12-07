import IntegralAnchorGeometry
import IntegralAnchorFrame

namespace Erdos132.IntegralChartLookup

open Erdos132.IntegralAnchor (Datum Pins Point Chart value value_plus value_minus value_multiply
  value_injective pin pointPlus pointMinus plus minus checkColumns centered differences independent
  generated triList covers_center covers_generated)
open Erdos132.IntegralAnchorGeometry (point metric gap shift combine distance_value same_reconstruction generated_eq)
open Erdos132.FieldTrilateration (det row gramDet difference reconstruct reconstruct_actual row_det)

noncomputable def site (d : Datum) (β : ℝ) (i : ℕ) := point β (pin d i)
noncomputable def label (d : Datum) (β : ℝ) (i : ℕ) := value β (d.lengths.getD i default)

theorem value_zero (β : ℝ) : value β (0,0)=0 := by simp [value]

theorem shift_eq (β : ℝ) (a b : Point) :
    point β (pointPlus a b)=shift (point β a) (point β b) := by
  apply Prod.ext <;> simp [point,pointPlus,shift,value_plus]

theorem combine_eq (β : ℝ) (c : Chart) (i j h : ℕ) :
    point β (generated c i j h)=combine (point β c.center)
      (point β (c.left.getD i default)) (point β (c.left.getD j default))
      (point β (c.right.getD i default)) (point β (c.right.getD h default)) := by
  apply Prod.ext <;> simp only [point,generated,pointPlus,pointMinus,value_plus,value_minus,combine] <;> ring

theorem independent_iff (d : Datum) {β : ℝ} (irr : Irrational β)
    (shape : β^2=(d.trace:ℝ)*β+d.constant) (t : Pins) :
    independent d t=true ↔ det (difference (site d β t.2.1) (site d β t.1))
        (difference (site d β t.2.2) (site d β t.1))≠0 := by
  let b := pointMinus (pin d t.2.1) (pin d t.1)
  let c := pointMinus (pin d t.2.2) (pin d t.1)
  have coord (i j : Nat) : point β (pointMinus (pin d i) (pin d j)) =
      difference (site d β i) (site d β j) := by
    apply Prod.ext <;> simp [point,pointMinus,difference,site,value_minus]
  rw [←coord,←coord]
  change (!(Erdos132.IntegralAnchor.multiply d b.1 c.2 == Erdos132.IntegralAnchor.multiply d b.2 c.1))=true ↔
    (value β b.1 * value β c.2 - value β b.2 * value β c.1) ≠ 0
  rw [←value_multiply d shape,←value_multiply d shape,sub_ne_zero]
  simp [Function.Injective.eq_iff (value_injective irr)]

theorem center_gaps {d : Datum} {β : ℝ} (shape : β^2=(d.trace:ℝ)*β+d.constant) {t : Pins}
    {q : Point} (checked : centered d t q=true) :
    gap (metric d β) (site d β t.1) (site d β t.2.1) (point β q)=0 ∧
    gap (metric d β) (site d β t.1) (site d β t.2.2) (point β q)=0 := by
  have e1 := congrArg (value β) (eq_of_beq (Bool.and_eq_true_iff.mp checked).1)
  have e2 := congrArg (value β) (eq_of_beq (Bool.and_eq_true_iff.mp checked).2)
  exact ⟨sub_eq_zero.mpr (by simpa only [site,←distance_value d shape] using e1),
    sub_eq_zero.mpr (by simpa only [site,←distance_value d shape] using e2)⟩

theorem difference_gaps {d : Datum} {β : ℝ} (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (t : Pins) (q : Point) :
    (value β (differences d t q).1,value β (differences d t q).2) =
      (gap (metric d β) (site d β t.1) (site d β t.2.1) (point β q),
       gap (metric d β) (site d β t.1) (site d β t.2.2) (point β q)) := by
  simp only [differences,value_minus,distance_value d shape,site,gap]

theorem at_center {d : Datum} {β : ℝ} (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (tr : d.circles=true) (en : d.enumeration=true) (t : Pins) (ht : t∈triList)
    (ind : independent d t=true) (z : ℝ × ℝ)
    (rows : det (row (metric d β) (site d β t.1) (site d β t.2.1))
      (row (metric d β) (site d β t.1) (site d β t.2.2))≠0)
    (eq1 : gap (metric d β) (site d β t.1) (site d β t.2.1) z=0)
    (eq2 : gap (metric d β) (site d β t.1) (site d β t.2.2) z=0) :
    ∃ q : Point,d.coversPoint q=true ∧ point β q=z := by
  obtain ⟨centeredAll,coverAll⟩ := Bool.and_eq_true_iff.mp tr
  have cover := List.all_eq_true.mp coverAll t ht
  simp only [ind,Bool.not_true,Bool.false_or] at cover
  obtain ⟨⟨t',q⟩,mem,hit⟩ := List.any_eq_true.mp cover
  change (t'==t)=true at hit
  replace hit : t'=t := eq_of_beq hit
  subst t'
  have eq := center_gaps shape (List.all_eq_true.mp centeredAll (t,q) mem)
  refine ⟨q,covers_center en (t,q) mem,?_⟩
  have same (a : ℝ × ℝ) (h₁ : gap (metric d β) (site d β t.1) (site d β t.2.1) a=0)
      (h₂ : gap (metric d β) (site d β t.1) (site d β t.2.2) a=0) :
      reconstruct (metric d β) (site d β t.1) (site d β t.2.1) (site d β t.2.2) 0 0 0=a :=
    same_reconstruction rows (by simpa only [sub_zero] using h₁) (by simpa only [sub_zero] using h₂)
  exact (same _ eq.1 eq.2).symm.trans (same _ eq1 eq2)

theorem at_chart {d : Datum} {β : ℝ} (irr : Irrational β) (shape : β^2=(d.trace:ℝ)*β+d.constant)
    (regular : gramDet (metric d β)≠0) (tr : d.anchors=true) (en : d.enumeration=true)
    (c : Chart) (mem : c∈d.charts) (i j h : Fin d.lengths.length) (z : ℝ × ℝ)
    (r₁ : Erdos132.FieldTrilateration.distance (metric d β) z (site d β c.pins.1)=label d β i)
    (r₂ : Erdos132.FieldTrilateration.distance (metric d β) z (site d β c.pins.2.1)=label d β j)
    (r₃ : Erdos132.FieldTrilateration.distance (metric d β) z (site d β c.pins.2.2)=label d β h) :
    ∃ q : Point,d.coversPoint q=true ∧ point β q=z := by
  have checks := List.all_eq_true.mp (Bool.and_eq_true_iff.mp tr).1 c mem
  obtain ⟨ic,columns⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨ind,cen⟩ := Bool.and_eq_true_iff.mp ic
  have independent := (independent_iff d irr shape c.pins).mp ind
  have rows := mul_ne_zero regular independent
  rw [←row_det] at rows
  obtain ⟨gap₁,gap₂⟩ := center_gaps shape cen
  let t := c.pins
  let foo := gap (metric d β) (site d β t.1) (site d β t.2.1)
  let bar := gap (metric d β) (site d β t.1) (site d β t.2.2)
  let o := point β c.center
  let U := fun i : Fin d.lengths.length => point β (c.left.getD i.val default)
  let V := fun i : Fin d.lengths.length => point β (c.right.getD i.val default)
  have both (a : Fin d.lengths.length) :
      (foo (shift o (U a))=label d β a ∧ bar (shift o (U a))=0) ∧
      (foo (shift o (V a))=0 ∧ bar (shift o (V a))=label d β a) := by
    have column := List.all_eq_true.mp columns a.val (List.mem_range.mpr a.isLt)
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp column
    have conv (q : Point) (x y : Erdos132.IntegralAnchor.Coeff)
        (hyp : differences d t (pointPlus c.center q)=(x,y)) :
        foo (shift o (point β q))=value β x ∧ bar (shift o (point β q))=value β y := by
      have eq := difference_gaps shape t (pointPlus c.center q)
      rw [hyp,shift_eq] at eq
      exact ⟨(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
    exact ⟨by simpa only [value_zero] using conv _ _ _ (eq_of_beq left),
      by simpa only [value_zero] using conv _ _ _ (eq_of_beq right)⟩
  have ans := generated_eq (metric d β) (site d β t.1) (site d β t.2.1) (site d β t.2.2) o U V
    (fun a : Fin d.lengths.length => label d β a) i j h rows gap₁ gap₂
    (fun a => (both a).1) (fun a => (both a).2)
  have actual := reconstruct_actual two_ne_zero (metric d β) z (site d β t.1) (site d β t.2.1)
    (site d β t.2.2) rows
  rw [r₁,r₂,r₃] at actual
  refine ⟨generated c i j h,covers_generated en c mem i.isLt j.isLt h.isLt,?_⟩
  rw [combine_eq]
  exact ans.symm.trans actual

end Erdos132.IntegralChartLookup
#print axioms Erdos132.IntegralChartLookup.independent_iff
#print axioms Erdos132.IntegralChartLookup.at_center
#print axioms Erdos132.IntegralChartLookup.at_chart
