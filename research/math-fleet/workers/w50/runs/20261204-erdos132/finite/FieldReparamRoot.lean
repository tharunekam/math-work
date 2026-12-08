import FieldReparamReal
import FieldReparamMatch
import FieldSpokePlaneRows

namespace Erdos132.FieldReparam
open Erdos132.FourCoefficient
open Erdos132.FieldSpoke (Model)

theorem monic_eval (m : Modulus) (t : ℝ) :
    eval t (monicCoefficients m)=equation m t := by
  cases m <;> simp [eval,monicCoefficients,equation] <;> ring

theorem reduced_eval {m : Modulus} (t : ℝ) {v : V} (closed : Closed m v) :
    eval t (reducedCoefficients m v)=FourCoefficient.eval v t := by
  cases m <;> simp_all [Closed,reducedCoefficients,eval,FourCoefficient.eval] <;> ring

/-- Each real root of the original factor gives the normalized coordinate and
a positive multiplier, with equality of all four evaluated palette entries. -/
theorem projective_root {r : Change} {m : Model} (checked : r.check=true)
    (data : «matches» r m=true) (closed : ∀ v∈m.palette, Closed m.m v)
    {u : ℝ} (original : eval u r.original=0) :
    let t := (u-(r.shift:ℝ))/(r.dilation:ℝ)
    0<(r.divisor:ℝ) ∧ equation m.m t=0 ∧
      r.oldPalette.map (eval u)=m.palette.map (fun v => (r.divisor:ℝ)*FourCoefficient.eval v t) := by
  let t := (u-(r.shift:ℝ))/(r.dilation:ℝ)
  obtain ⟨dpositive,vpositive,_,_,_,_⟩ := of_decide_eq_true checked
  have dpos : 0<(r.dilation:ℝ) := by exact_mod_cast dpositive
  have vpos : 0<(r.divisor:ℝ) := by exact_mod_cast vpositive
  have change : (r.dilation:ℝ)*t+r.shift=u := by
    dsimp only [t]
    field_simp [dpos.ne']
    <;> ring
  have h := transport checked t
  rw [change,original] at h
  obtain ⟨hm,list⟩ := (of_decide_eq_true data :
    r.normalized=monicCoefficients m.m ∧ r.newPalette=m.palette.map (reducedCoefficients m.m))
  have positive : (0:ℤ)<factorScale r := pow_pos dpositive _
  have nf : (factorScale r:ℝ)≠0 := by exact_mod_cast positive.ne'
  have vanish := (mul_eq_zero.mp h.1.symm).resolve_left nf
  refine ⟨vpos,?_,?_⟩
  · rw [hm,monic_eval] at vanish
    exact vanish
  · rw [h.2,list,List.map_map]
    apply List.map_congr_left
    intro v hv
    exact congrArg ((r.divisor:ℝ)*·) (reduced_eval t (closed v hv))

end Erdos132.FieldReparam
#print axioms Erdos132.FieldReparam.monic_eval
#print axioms Erdos132.FieldReparam.reduced_eval
#print axioms Erdos132.FieldReparam.projective_root
