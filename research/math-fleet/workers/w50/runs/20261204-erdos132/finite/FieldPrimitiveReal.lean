import FieldPrimitive
import FieldReparamRoot

namespace Erdos132.FieldReparam
open Erdos132.FourCoefficient (equation Closed)
open Erdos132.FieldSpoke (Model)

theorem primitive_eval {h : Primitive} {r : Change} (checked : h.check r=true) (u : ℝ) :
    eval ((h.leading:ℝ)*u) r.original =
      (h.leading:ℝ)^(h.factor.length-2)*eval u h.factor := by
  obtain ⟨_,_,_,_,coeff,_⟩ := of_decide_eq_true checked
  have same := congrArg (eval u) coeff
  simpa only [eval_affine,Int.cast_zero,add_zero,eval_scale,Int.cast_pow] using same

/-- Start at the primitive projective root printed by the Gram certificate.
The 93 nonmonic factors require the leading multiplier before the affine shift. -/
theorem normalize_primitive_root {h : Primitive} {r : Change} {m : Model}
    (raw : h.check r=true) (changed : r.check=true)
    (data : «matches» r m=true) (closed : ∀ v∈m.palette, Closed m.m v)
    {u : ℝ} (original : eval u h.factor=0) :
    let Y := (h.leading:ℝ)*u
    let t := (Y-(r.shift:ℝ))/(r.dilation:ℝ)
    0<(r.divisor:ℝ) ∧ equation m.m t=0 ∧
      r.oldPalette.map (eval Y)=
        m.palette.map (fun v => (r.divisor:ℝ)*Erdos132.FourCoefficient.eval v t) := by
  apply projective_root changed data closed
  rw [primitive_eval raw,original,mul_zero]

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.primitive_eval
#print axioms Erdos132.FieldReparam.normalize_primitive_root
