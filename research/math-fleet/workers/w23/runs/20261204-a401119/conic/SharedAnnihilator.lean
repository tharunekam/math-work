import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

variable {K : Type*} [Field K] [CharP K 2]

def oppositeDerivative (F Q : K →+* K) (x : K) : K :=
  (x+1)*F (x+1)*Q (x+1)+x*F x*Q x

def oppositeLinear (F : K →+* K) (T u : K) : K :=
  (T+1)*F u+u^2+T*u

def oppositeTraceMap (F : K →+* K) (T : K) : K := (T+1)*F T

def oppositeAdjoint (F J : K →+* K) (T y : K) : K :=
  y*(T+1)+J y+F (y*T)

theorem opposite_derivative_normal (F Q : K →+* K) (x : K) :
    oppositeDerivative F Q x=(x+Q x+1)*F x+x*Q x+(x+Q x+1) := by
  simp only [oppositeDerivative,map_add,map_one]
  linear_combination (x*F x*Q x)*CharTwo.add_self_eq_zero (1:K)

theorem opposite_derivative_slice (F Q : K →+* K) (x u : K) (hu : Q u=u) :
    oppositeDerivative F Q (x+u)=oppositeDerivative F Q x+oppositeLinear F (x+Q x) u := by
  have he : x+u+Q (x+u)=x+Q x := by
    rw [map_add,hu]
    linear_combination CharTwo.add_self_eq_zero u
  rw [opposite_derivative_normal,opposite_derivative_normal,he,map_add,map_add,hu]
  unfold oppositeLinear
  ring

theorem opposite_derivative_trace (F Q : K →+* K) (x : K)
    (hq : Q (Q x)=x) (hc : Q (F x)=F (Q x)) :
    oppositeDerivative F Q x+Q (oppositeDerivative F Q x)=oppositeTraceMap F (x+Q x) := by
  rw [opposite_derivative_normal]
  simp only [map_add,map_mul,map_one,hq,hc,oppositeTraceMap]
  linear_combination CharTwo.add_self_eq_zero (x*Q x+x+Q x+1)

theorem opposite_origin_value (F Q : K →+* K) (T z : K) (hT : Q T=T) (hz : z+Q z=1) :
    oppositeDerivative F Q (T*z)=oppositeTraceMap F T*F z+T^2*(z^2+z)+(T+1) := by
  have hq : Q z=z+1 := by linear_combination hz+CharTwo.add_self_eq_zero (Q z)-CharTwo.add_self_eq_zero (z+Q z)
  have ht : T*z+Q (T*z)=T := by rw [map_mul,hT];linear_combination T*hz
  rw [opposite_derivative_normal,ht,map_mul,map_mul,hT,hq]
  unfold oppositeTraceMap
  ring

theorem opposite_origin_offset (F Q : K →+* K) (T S z : K) (hT : Q T=T) (hS : Q S=S)
    (hz : z+Q z=1) (he : oppositeTraceMap F T=oppositeTraceMap F S) :
    oppositeDerivative F Q (T*z)+oppositeDerivative F Q (S*z)=(T+S)^2*(z^2+z)+(T+S) := by
  rw [opposite_origin_value F Q T z hT hz,opposite_origin_value F Q S z hS hz,he]
  linear_combination CharTwo.add_self_eq_zero (oppositeTraceMap F S*F z+1) -
    (z^2+z)*CharTwo.add_self_eq_zero (T*S)

theorem opposite_trace_pair_iff (F : K →+* K) (T d : K) :
    oppositeTraceMap F (T+d)=oppositeTraceMap F T ↔ d*F T=(T+d+1)*F d := by
  simp only [oppositeTraceMap,map_add]
  constructor <;> intro e
  · linear_combination e-CharTwo.add_self_eq_zero ((T+d+1)*F d)
  · linear_combination e+CharTwo.add_self_eq_zero ((T+d+1)*F d)

theorem opposite_trace_coordinate_iff (F : K →+* K) (u d : K) (hd : d≠0) :
    oppositeTraceMap F (u*d+d)=oppositeTraceMap F (u*d) ↔ d*(F u+u+1)=1 := by
  rw [opposite_trace_pair_iff,map_mul]
  have hn : F d≠0 := (map_ne_zero F).mpr hd
  constructor
  · intro he
    have hh : (d*F u)*(F d)=(u*d+d+1)*F d := by simpa only [mul_assoc] using he
    have h := mul_right_cancel₀ hn hh
    linear_combination h+CharTwo.add_self_eq_zero (u*d+d)
  · intro he
    have h : d*F u=u*d+d+1 := by
      linear_combination he-CharTwo.add_self_eq_zero (u*d+d)
    rw [←mul_assoc,h]

omit [CharP K 2] in
theorem opposite_adjoint_shift (F J : K →+* K) (T d y : K) :
    oppositeAdjoint F J (T+d) y=oppositeAdjoint F J T y+(y*d+F (y*d)) := by
  simp only [oppositeAdjoint,map_mul,map_add]
  ring

theorem opposite_adjoint_scaled (F J : K →+* K) (T d y : K)
    (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) (hf : F (y*d)=y*d) :
    d*oppositeAdjoint F J T y=d*(J y+y*d) := by
  have hp := (opposite_trace_pair_iff F T d).mp he
  rw [map_mul] at hf
  calc
    _=d*y*(T+1)+d*J y+F y*(d*F T) := by rw [oppositeAdjoint,map_mul];ring
    _=d*y*(T+1)+d*J y+(F y*F d)*(T+d+1) := by rw [hp]; ring
    _=_ := by rw [hf];linear_combination (y*d)*CharTwo.add_self_eq_zero (T+1)

theorem opposite_common_iff (F J : K →+* K) (T d y : K) (hd : d≠0)
    (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J (T+d) y=0 ↔ F (y*d)=y*d ∧ J y=y*d := by
  rw [opposite_adjoint_shift]
  constructor
  · rintro ⟨h0,h1⟩
    rw [h0,zero_add] at h1
    have hf := (CharTwo.add_eq_zero.mp h1).symm
    have hh := opposite_adjoint_scaled F J T d y he hf
    rw [h0,mul_zero] at hh
    exact ⟨hf,CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hd)⟩
  · rintro ⟨hf,hj⟩
    have hh := opposite_adjoint_scaled F J T d y he hf
    rw [hj,CharTwo.add_self_eq_zero,mul_zero] at hh
    have h0 := (mul_eq_zero.mp hh).resolve_left hd
    exact ⟨h0,by rw [h0,hf,CharTwo.add_self_eq_zero,add_zero]⟩

theorem opposite_common_nonzero_iff (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (T d y : K) (hd : d≠0) (hy : y≠0) (he : oppositeTraceMap F (T+d)=oppositeTraceMap F T) :
    oppositeAdjoint F J T y=0 ∧ oppositeAdjoint F J (T+d) y=0 ↔ F d=d ∧ y=(d⁻¹)^2 := by
  rw [opposite_common_iff F J T d y hd he]
  constructor
  · rintro ⟨hf,hj⟩
    have hz : y*d≠0 := mul_ne_zero hy hd
    have hh := hf
    rw [map_mul,hF y,hj] at hh
    have hmul : (y*d)*F d=1 := by
      apply mul_left_cancel₀ hz
      linear_combination hh
    have hfix : y*d*F (F d)=1 := by
      simpa only [map_mul,map_one,hf] using congrArg F hmul
    have hdd : F d=d := F.injective (mul_left_cancel₀ hz (hfix.trans hmul.symm))
    refine ⟨hdd,?_⟩
    rw [hdd] at hmul
    field_simp [hd]
    linear_combination hmul
  · rintro ⟨hdd,rfl⟩
    have hjs : J d ^ 2=d := (hF d).symm.trans hdd
    have hn : J d≠0 := (map_ne_zero J).mpr hd
    constructor
    · simp only [map_mul,map_pow,map_inv₀,hdd]
    · rw [map_pow,map_inv₀,inv_pow,hjs]
      field_simp [hd]

end MathFleet.W23.A401119
