import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NormEightAlgebra
import FleetResearch.W23.A401119.NormEightTrace
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_center_add_one (x : K) : normEightCenter (x+1)=normEightCenter x := by
  rw [norm_eight_center_add]
  simp [normEightCenter,CharTwo.add_self_eq_zero]

theorem norm_eight_centers_injective {h k : K} (hh : normEightCenter h≠0)
    (hk : normEightCenter k≠0) (hne : normEightCenter h≠normEightCenter k) :
    Function.Injective (fun i => normEightCenter (normEightShifts h k i)) := by
  let u:=normEightCenter h
  let v:=normEightCenter k
  change u≠0 at hh
  change v≠0 at hk
  change u≠v at hne
  have hv : u+v≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
  have hu1 : u+v≠u := fun e => hk (add_left_cancel (show u+v=u+0 by simpa using e))
  have hv1 : u+v≠v := fun e => hh (add_right_cancel (show u+v=0+v by simpa using e))
  have hf (i : Fin 4) : normEightCenter (normEightShifts h k i)=![0,u,v,u+v] i := by
    fin_cases i
    · change (0:K)^2+0=0
      simp
    · rfl
    · rfl
    · exact norm_eight_center_add h k
  intro i j e
  rw [hf,hf] at e
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hh,Ne.symm hk,Ne.symm hne,Ne.symm hv,
    Ne.symm hu1,Ne.symm hv1]

def normEightLinear (T h : K) : K := (T+1)*h^8+h^2+T*h

theorem norm_eight_add_pow (x y : K) : (x+y)^8=x^8+y^8 := by
  change (x+y)^(2^3)=x^(2^3)+y^(2^3)
  rw [add_pow_char_pow]

theorem norm_eight_linear_add (T h k : K) :
    normEightLinear T (h+k)=normEightLinear T h+normEightLinear T k := by
  simp only [normEightLinear,norm_eight_add_pow,norm_eight_square_add]
  ring

theorem norm_eight_four_shifts {T h k : K} (hh : normEightLinear T h=0)
    (hk : normEightLinear T k=0) (i : Fin 4) : normEightLinear T (normEightShifts h k i)=0 := by
  fin_cases i
  · simp [normEightShifts,normEightLinear]
  · exact hh
  · exact hk
  · change normEightLinear T (h+k)=0
    rw [norm_eight_linear_add,hh,hk,add_zero]

theorem norm_eight_frobenius_delta (m : ℕ) (x : K) :
    normEightDelta (iterateFrobenius K 2 m) x=(x+1)^(2^m+9)+x^(2^m+9) := by
  simp only [normEightDelta,iterateFrobenius_def,pow_add]
  ring

theorem norm_eight_pair_cubic (h : K) :
    (h^2+h)*normEightCubic (h^2+h)=h^8+h := by
  have sq := norm_eight_square_add (h^2) h
  have qu := norm_eight_square_add (h^4) (h^2)
  calc
    _ = (h^2+h)+(h^2+h)^2+((h^2+h)^2)^2 := by unfold normEightCubic; ring
    _ = (h^2+h)+(h^4+h^2)+(h^8+h^4) := by
      rw [show (h^2+h)^2=h^4+h^2 by simpa only [← pow_mul] using sq]
      rw [show (h^4+h^2)^2=h^8+h^4 by simpa only [← pow_mul] using qu]
    _ = _ := by linear_combination CharTwo.add_self_eq_zero (h^2)+CharTwo.add_self_eq_zero (h^4)

theorem norm_eight_root_of_cubic (T h : K)
    (ht : (T+1)*normEightCubic (h^2+h)=1) : normEightLinear T h=0 := by
  have e : (T+1)*(h^8+h)=h^2+h := by
    rw [←norm_eight_pair_cubic]
    linear_combination (h^2+h)*ht
  unfold normEightLinear
  linear_combination e+CharTwo.add_self_eq_zero (h^2)

theorem norm_eight_delta_eq (Q : K →+* K) (x : K) :
    normEightDelta Q x=(x+Q x+1)*x^8+x*Q x+(x+Q x+1) := by
  simp only [normEightDelta,norm_eight_add_pow,map_add,map_one,one_pow]
  linear_combination (x^8*x*Q x)*CharTwo.add_self_eq_zero (1:K)

end

end MathFleet.W23.A401119
