import PhysicalConicGramSoundness
import PhysicalConicParameterCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ConicGram

noncomputable def denominator (F : Family) (t : ℝ) : ℝ := F.quad.a+F.quad.b*t+F.quad.c*t^2
noncomputable def gradient (F : Family) (t : ℝ) : ℝ := gradX F+gradY F*t
noncomputable def chartU (F : Family) (t : ℝ) : ℝ :=
  (F.base.1*denominator F t-gradient F t)/denominator F t
noncomputable def chartV (F : Family) (t : ℝ) : ℝ :=
  (F.base.2*denominator F t-t*gradient F t)/denominator F t

private theorem bad_palette (F : Family) (x y d : Int) (dn : d≠0) (scale : 0<F.scale)
    (n : Nat → ℝ) (positive : ∀ c,c<5 → 0<n c)
    (distinct : ∀ i j,i<5 → j<5 → i≠j → n i≠n j)
    (values : ∀ i,i<5 → F.scale*n i=linearValue (line F i) ((x:ℝ)/(d:ℝ)) ((y:ℝ)/(d:ℝ)))
    (bad : degenerates F x y d=true) : False := by
  have dnr : (d:ℝ)≠0 := by exact_mod_cast dn
  have scaleR : (F.scale:ℝ)≠0 := by exact_mod_cast (ne_of_gt scale)
  have measured (i : Nat) (hi : i<5) :
      ((d:ℝ)*F.scale)*n i=(linInteger (line F i) x y d:ℝ) := by
    have h:=values i hi
    unfold linearValue at h
    unfold linInteger
    push_cast
    field_simp [dnr] at h
    linear_combination h
  obtain ⟨i,member,which⟩:=List.any_eq_true.mp bad
  have i5:=List.mem_range.mp member
  rcases Bool.or_eq_true_iff.mp which with zero|repeat
  · have h : linInteger (line F i) x y d=0 := of_decide_eq_true zero
    have v:=measured i i5
    rw [h,Int.cast_zero] at v
    exact (mul_ne_zero (mul_ne_zero dnr scaleR) (ne_of_gt (positive i i5))) v
  · obtain ⟨j,mj,same⟩:=List.any_eq_true.mp repeat
    have ji:=List.mem_range.mp mj
    have h : linInteger (line F i) x y d=linInteger (line F j) x y d := of_decide_eq_true same
    have left:=measured i i5
    rw [h,←measured j (ji.trans i5)] at left
    exact distinct i j i5 (ji.trans i5) (Nat.ne_of_gt ji) (mul_left_cancel₀ (mul_ne_zero dnr scaleR) left)

/-- A nonsingular rational point is removed by a palette degeneracy. The
second intersection on its vertical line is removed by another checked
degeneracy, so every positive injective physical palette has a finite slope. -/
theorem finite_slope (F : Family) (proper : properParam F=true) (n : Nat → ℝ)
    (u v : ℝ) (curve : quadValue F.quad u v=0)
    (positive : ∀ c,c<5 → 0<n c) (distinct : ∀ i j,i<5 → j<5 → i≠j → n i≠n j)
    (palette : ∀ i,i<5 → F.scale*n i=linearValue (line F i) u v) :
    ∃ t, denominator F t≠0 ∧ u=chartU F t ∧ v=chartV F t := by
  obtain ⟨left,vertical⟩:=Bool.and_eq_true_iff.mp proper
  obtain ⟨arithmetic,baseBad⟩:=Bool.and_eq_true_iff.mp left
  have h : 0<F.scale ∧ quadInteger F.quad F.base.1 F.base.2=0 ∧ F.quad.c≠0 ∧ resultant F≠0 :=
    of_decide_eq_true arithmetic
  let a:ℝ:=F.base.1
  let b:ℝ:=F.base.2
  have onBase : quadValue F.quad a b=0 := by
    unfold quadValue
    have hb:=congrArg (fun k : Int=>(k:ℝ)) h.2.1
    dsimp [quadInteger] at hb
    push_cast at hb
    dsimp [a,b]
    linear_combination hb
  have c0 : (F.quad.c:ℝ)≠0 := by exact_mod_cast h.2.2.1
  have off : u≠a := by
    intro ua
    have factor : (v-b)*(F.quad.c*(v-b)+gradY F)=0 := by
      dsimp [gradY]
      push_cast
      rw [ua] at curve
      dsimp [a,b] at curve onBase ⊢
      unfold quadValue at curve onBase
      linear_combination curve-onBase
    rcases mul_eq_zero.mp factor with vb|other
    · have ve : v=b := sub_eq_zero.mp vb
      apply bad_palette F F.base.1 F.base.2 1 (by decide) h.1 n positive distinct _ baseBad
      intro i hi
      simpa only [Int.cast_one,div_one,ua,ve,a,b] using palette i hi
    · have f : v=((F.base.2*F.quad.c-gradY F:Int):ℝ)/(F.quad.c:ℝ) := by
        apply (eq_div_iff c0).mpr
        push_cast
        dsimp [b] at other
        linear_combination other
      have g : ((F.base.1*F.quad.c:Int):ℝ)/(F.quad.c:ℝ)=a := by
        push_cast
        exact mul_div_cancel_right₀ _ c0
      apply bad_palette F (F.base.1*F.quad.c) (F.base.2*F.quad.c-gradY F) F.quad.c
        h.2.2.1 h.1 n positive distinct _ vertical
      intro i hi
      simpa only [g,←ua,←f] using palette i hi
  let t:ℝ:=(v-b)/(u-a)
  have delta : u-a≠0 := sub_ne_zero.mpr off
  have slope : t*(u-a)=v-b := (div_mul_cancel₀ _ delta)
  have ve : v=b+t*(u-a) := by linarith only [slope]
  have factor : (u-a)*(denominator F t*(u-a)+gradient F t)=0 := by
    unfold denominator gradient gradX gradY
    push_cast
    rw [ve] at curve
    dsimp [a,b] at curve onBase ⊢
    unfold quadValue at curve onBase
    linear_combination curve-onBase
  have equation:=(mul_eq_zero.mp factor).resolve_left delta
  have good : denominator F t≠0 := by
    intro zero
    have van : gradient F t=0 := by simpa only [zero,zero_mul,zero_add] using equation
    have identity : (resultant F:ℝ) =
        (gradY F:ℝ)^2*denominator F t - F.quad.c*(gradient F t)^2 -
        (F.quad.b*gradY F-2*F.quad.c*gradX F)*gradient F t := by
      unfold resultant denominator gradient
      push_cast
      ring
    rw [zero,van] at identity
    have result : (resultant F:ℝ)=0 := by simpa using identity
    exact h.2.2.2 (by exact_mod_cast result)
  refine ⟨t,good,?_,?_⟩
  · unfold chartU
    apply (eq_div_iff good).mpr
    change u*denominator F t=a*denominator F t-gradient F t
    linear_combination equation
  · unfold chartV
    apply (eq_div_iff good).mpr
    change v*denominator F t=b*denominator F t-t*gradient F t
    rw [ve]
    linear_combination t*equation

end Erdos132.ConicGram
#print axioms Erdos132.ConicGram.finite_slope
