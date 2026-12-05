module
prelude
public import BoseDegreeAlgebra

@[expose] public section
namespace Erdos41.BoseDegreeThree
open Lean.Grind
universe u
variable {K : Type u} [Field K]

theorem quartic_parameters (B : Base K) (t a b c u : K)
    (ha : B.Mem a) (hb : B.Mem b) (hc : B.Mem c) (hu : B.Mem u)
    (ind : Independent B t) (different : t^4≠1)
    (cubic : t^3+a*t^2+b*t+c=0) (line : t^5-1=u*(t^4-1)) :
    ∃ s : K, B.Mem s ∧ s≠0 ∧ den s≠0 ∧
      den s*a=s+s^2+s^3 ∧ den s*b=s^2+s^3 ∧ den s*c=s^3 := by
  let w:=u-1
  have hw : B.Mem w := B.sub hu B.one
  have first : (t-1)*(t^4-w*(t^3+t^2+t+1))=0 := by
    rw [show w=u-1 from rfl,factor5,line,selfsub]
  have hq : t^4-w*(t^3+t^2+t+1)=0 := by
    rcases Field.of_mul_eq_zero first with h|h
    · exact False.elim (different ((congrArg (fun v : K => v^4) (subeq h)).trans (power_one K)))
    · exact h
  let s:=a+w
  have hs : B.Mem s := B.add ha hw
  have eq : (s*c-w)+(s*b-c-w)*t+(s*a-b-w)*t^2=0 := by
    rw [residual4 t s w a b c rfl,hq,cubic,Semiring.mul_zero,selfsub]
  obtain ⟨e0,e1,e2⟩:=ind _ _ _ (B.sub (B.mul hs hc) hw)
    (B.sub (B.sub (B.mul hs hb) hc) hw) (B.sub (B.sub (B.mul hs ha) hb) hw) eq
  have ea : a=s-w := undo a w
  have eb : b=s^2-(s+1)*w := by
    calc b=s*a-w := isolate e2
         _=s^2-(s+1)*w := by rw [ea,coeffB]
  have ec : c=s^3-(s^2+s+1)*w := by
    calc c=s*b-w := isolate e1
         _=s^3-(s^2+s+1)*w := by rw [eb,coeffC]
  have sw0 : s^4-w*den s=0 := by
    rw [← residualS,← ec]
    exact e0
  have sn : s≠0 := by
    intro z
    have wh : w=0 := (by simpa only [z,Semiring.zero_mul] using (subeq e0).symm)
    have th : t^4=0 := by simpa only [wh,Semiring.zero_mul,subzero] using hq
    exact ind.nonzero (Field.of_pow_eq_zero t 4 th)
  have dn : den s≠0 := by
    intro z
    have uz : s^4=0 := by simpa only [z,Semiring.mul_zero,subzero] using sw0
    exact sn (Field.of_pow_eq_zero s 4 uz)
  refine ⟨s,hs,sn,dn,?_,?_,?_⟩
  · apply subeq
    rw [ea,denA]
    exact sw0
  · apply subeq
    rw [eb,denB,sw0,Semiring.mul_zero]
  · apply subeq
    rw [ec,denC,sw0,Semiring.mul_zero]

end Erdos41.BoseDegreeThree
#print axioms Erdos41.BoseDegreeThree.quartic_parameters
