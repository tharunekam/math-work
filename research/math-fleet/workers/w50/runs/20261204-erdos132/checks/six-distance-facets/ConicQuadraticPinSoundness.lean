import ConicQuadraticSignSoundness
import ConicFiberCoordinateSoundness
import ConicObserverPolynomialSoundness

namespace Erdos132.ConicFiber
open Erdos132.ConicFrame (Diagram xrow yrow)
open Erdos132.ConicSpokes (val_sub)
open Erdos132.RealRootCover (val val_add val_scale)

private theorem sqrt_between (D : Int) (hd : 0<D) (h : sqrtOK D=true) :
    (sqrtLo:ℝ)≤D*Real.sqrt 3 ∧ (D:ℝ)*Real.sqrt 3≤(sqrtLo+1:ℝ) := by
  have z:=sqrt_box_rep D hd h
  exact ⟨z.1,by simpa [sqrtBox,RoundedInterval.whole] using z.2⟩

private theorem interpolate (lo hi S y lower upper : ℝ)
    (root : lo≤S ∧ S≤hi) (a : lower<lo*y) (b : lo*y<upper)
    (c : lower<hi*y) (d : hi*y<upper) : lower<S*y ∧ S*y<upper := by
  by_cases sign : 0≤y
  · exact ⟨lt_of_lt_of_le a (mul_le_mul_of_nonneg_right root.1 sign),
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right root.2 sign) d⟩
  · exact ⟨lt_of_lt_of_le c (mul_le_mul_of_nonpos_right root.2 (le_of_not_ge sign)),
      lt_of_le_of_lt (mul_le_mul_of_nonpos_right root.1 (le_of_not_ge sign)) b⟩

/-- Every real specialization of a signed cell satisfies the original
seven Cartesian pin-box requirements in the observer extension bank. -/
theorem signed_pin_enclosed (C : Diagram) (E : Fiber) (cert : signedPins C E=true)
    (t : ℝ) (bay : (E.lo:ℝ)≤E.D*t ∧ E.D*t≤(E.hi:ℝ)) (i : Nat) (hi : i<7) :
    let q := val t C.common
    let a := val t (xrow C i)
    let b := val t (yrow C i)
    let x := (2*a+b)/(6*q)
    let y := (Real.sqrt 3*b)/(6*q)
    let c := center E i
    ((c.1:ℝ)-3≤10000000000*x ∧ 10000000000*x≤(c.1:ℝ)+3) ∧
      ((c.2:ℝ)-3≤10000000000*y ∧ 10000000000*y≤(c.2:ℝ)+3) := by
  obtain ⟨a,all⟩:=Bool.and_eq_true_iff.mp cert
  obtain ⟨a,qOK⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨a,sqrt⟩:=Bool.and_eq_true_iff.mp a
  obtain ⟨hd,span,_⟩:=of_decide_eq_true a
  have posQ:=positive_on_bay E C.common t hd span qOK bay
  have rad:=sqrt_between E.D hd sqrt
  have den : 0<(6:ℝ)*val t C.common:=mul_pos (by norm_num) posQ
  have hdR : 0<(E.D:ℝ):=by exact_mod_cast hd
  have signs:=List.all_eq_true.mp all i (List.mem_range.mpr hi)
  have vals (p) (mem : p∈boundaries C E i) : 0<val t p:=
    positive_on_bay E p t hd span (List.all_eq_true.mp signs p mem) bay
  have get (j : Fin 6) : 0<val t ((boundaries C E i)[j.val]'(by simpa [boundaries] using j.isLt)) :=
    vals _ (List.getElem_mem _)
  have xl:=get 0
  have xu:=get 1
  have yl:=get 2
  have yu:=get 3
  have zl:=get 4
  have zu:=get 5
  simp only [boundaries,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_one,
    val_add,val_scale,val_sub] at xl xu yl yu zl zu
  norm_num at xl xu yl yu zl zu
  push_cast at xl xu yl yu zl zu
  let K:ℝ:=10000000000
  let b:=val t (yrow C i)
  let q:=val t C.common
  let cy:ℝ:=(center E i).2
  have lowLo : 6*E.D*(cy-3)*q<(sqrtLo:ℝ)*(K*b) := by dsimp [K,b,q,cy]; linarith only [yl]
  have highLo : (sqrtLo:ℝ)*(K*b)<6*E.D*(cy+3)*q := by dsimp [K,b,q,cy]; linarith only [yu]
  have lowHi : 6*E.D*(cy-3)*q<(sqrtLo+1:ℝ)*(K*b) := by dsimp [K,b,q,cy]; linarith only [zl]
  have highHi : (sqrtLo+1:ℝ)*(K*b)<6*E.D*(cy+3)*q := by dsimp [K,b,q,cy]; linarith only [zu]
  obtain ⟨sy,ty⟩:=interpolate _ _ _ _ _ _ rad lowLo highLo lowHi highHi
  have lowerY : (cy-3)*(6*q)≤K*(Real.sqrt 3*b) := by
    apply (le_of_lt ((mul_lt_mul_iff_right₀ hdR).mp ?_))
    linarith only [sy]
  have upperY : K*(Real.sqrt 3*b)≤(cy+3)*(6*q) := by
    apply (le_of_lt ((mul_lt_mul_iff_right₀ hdR).mp ?_))
    linarith only [ty]
  dsimp only
  rw [←mul_div_assoc,←mul_div_assoc]
  exact ⟨⟨(le_div_iff₀ den).mpr (by linarith only [xl]),(div_le_iff₀ den).mpr (by linarith only [xu])⟩,
    ⟨(le_div_iff₀ den).mpr lowerY,(div_le_iff₀ den).mpr upperY⟩⟩

end Erdos132.ConicFiber
#print axioms Erdos132.ConicFiber.signed_pin_enclosed
