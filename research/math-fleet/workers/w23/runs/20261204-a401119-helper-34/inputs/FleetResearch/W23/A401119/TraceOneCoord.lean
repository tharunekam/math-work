import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TraceOneLift

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

/-- The parameter on inverse pairs of nontrivial circle elements. -/
def normOneCoord (w : K) : K := w+w⁻¹

theorem normOneCoord_inv (w : K) : normOneCoord w⁻¹=normOneCoord w := by
  simp only [normOneCoord,inv_inv,add_comm]

/-- The circle coordinate loses precisely the distinction between w and w inverse. -/
theorem normOneCoord_eq_iff {v w : K} (hv : v≠0) (hw : w≠0) :
    normOneCoord v=normOneCoord w ↔ v=w ∨ v=w⁻¹ := by
  constructor
  · intro e
    have e' : v*(w+w⁻¹)=v^2+1 := by
      change v+v⁻¹=w+w⁻¹ at e
      rw [←e,mul_add,←pow_two,mul_inv_cancel₀ hv]
    have hz : (v+w)*(v+w⁻¹)=0 := by
      calc
        (v+w)*(v+w⁻¹) = (v^2+v*(w+w⁻¹))+w*w⁻¹ := by ring
        _ = (v^2+v^2)+(1+1) := by rw [e',mul_inv_cancel₀ hw]; ring
        _ = 0 := by rw [CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero,zero_add]
    rcases mul_eq_zero.mp hz with ha|ha
    · exact Or.inl (CharTwo.add_eq_zero.mp ha)
    · exact Or.inr (CharTwo.add_eq_zero.mp ha)
  · rintro (rfl|rfl)
    · rfl
    · exact normOneCoord_inv _

theorem normOneCoord_ne_zero {w : K} (hw0 : w≠0) (hw1 : w≠1) :
    normOneCoord w≠0 := by
  intro h
  have hi : w=w⁻¹ := CharTwo.add_eq_zero.mp h
  have hs : w^2=1 := calc
    w^2=w*w := pow_two _
    _=w*w⁻¹ := congrArg (w*·) hi
    _=1 := mul_inv_cancel₀ hw0
  exact normOneLift_denom_ne_zero hw1 (by rw [hs,CharTwo.add_self_eq_zero])

theorem normOneCoord_fixed {w : K} {m : ℕ} (hw : w^(2^m+1)=1) :
    (normOneCoord w)^(2^m)=normOneCoord w := by
  unfold normOneCoord
  rw [add_pow_char_pow,inv_pow,normOneCircle_frobenius hw,inv_inv,add_comm]

/-- From the two circle roots, dividing one root by its coordinate gives
a trace-one Artin–Schreier root. This is the forward half of the H criterion. -/
theorem normOneCoord_quadratic_root {w : K} {m : ℕ} (hw : w^(2^m+1)=1) (hw1 : w≠1) :
    let h:=normOneCoord w
    let y:=w/h
    y^(2^m)=y+1 ∧ y^2+y=(h⁻¹)^2 := by
  let h:=normOneCoord w
  change (w/h)^(2^m)=w/h+1 ∧ (w/h)^2+w/h=(h⁻¹)^2
  have hw0:=normOneCircle_ne_zero hw
  have hh : h≠0 := normOneCoord_ne_zero hw0 hw1
  have hfix : h^(2^m)=h := normOneCoord_fixed hw
  have hadd : w+h=w⁻¹ := by
    change w+(w+w⁻¹)=w⁻¹
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  constructor
  · calc
      (w/h)^(2^m) = w⁻¹/h := by rw [div_pow,normOneCircle_frobenius hw,hfix]
      _ = (w+h)/h := by rw [hadd]
      _ = w/h+1 := by rw [add_div,div_self hh]
  · have hp : w^2+w*h=1 := calc
      w^2+w*h = (w^2+w^2)+w*w⁻¹ := by unfold h normOneCoord; ring
      _ = 1 := by rw [CharTwo.add_self_eq_zero,zero_add,mul_inv_cancel₀ hw0]
    apply mul_right_cancel₀ (pow_ne_zero 2 hh)
    calc
      ((w/h)^2+w/h)*h^2 = w^2+w*h := by field_simp <;> ring
      _ = (h⁻¹)^2*h^2 := by rw [hp,←mul_pow,inv_mul_cancel₀ hh,one_pow]

/-- Conversely, every nonzero fixed h and trace-one root of its normalized
quadratic supply an actual nontrivial circle root in the current field. -/
theorem normOneCoord_of_quadratic_root {h y : K} {m : ℕ} (hh : h≠0)
    (hfix : h^(2^m)=h) (hyq : y^(2^m)=y+1) (hy : y^2+y=(h⁻¹)^2) :
    ∃ w : K, w^(2^m+1)=1 ∧ w≠1 ∧ normOneCoord w=h := by
  let w:=h*y
  have hp : w*(w+h)=1 := calc
    w*(w+h) = h^2*(y^2+y) := by unfold w; ring
    _ = 1 := by rw [hy,←mul_pow,mul_inv_cancel₀ hh,one_pow]
  have hw0 : w≠0 := by
    intro e
    rw [e,zero_mul] at hp
    exact zero_ne_one hp
  have hi : w+h=w⁻¹ := by
    apply mul_left_cancel₀ hw0
    rw [hp,mul_inv_cancel₀ hw0]
  have hwq : w^(2^m)=w+h := by
    unfold w
    rw [mul_pow,hfix,hyq,mul_add,mul_one]
  have hc : w^(2^m+1)=1 := by rw [pow_succ,hwq,mul_comm,hp]
  have eqh : normOneCoord w=h := by
    unfold normOneCoord
    rw [←hi,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
  refine ⟨w,hc,?_,eqh⟩
  intro e
  exact hh (by rw [←eqh,e,normOneCoord,inv_one,CharTwo.add_self_eq_zero])

end MathFleet.W23.A401119
