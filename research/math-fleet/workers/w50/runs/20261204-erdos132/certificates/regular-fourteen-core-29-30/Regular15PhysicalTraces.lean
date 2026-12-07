import Regular15QuarticValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Erdos132.RegularFifteenCoreCounts
open Quartic

noncomputable def phiAngle : ℝ := Real.pi/15
noncomputable def realTrace (i : ℕ) : ℝ := 2*Real.cos ((i:ℝ)*phiAngle)
noncomputable def theta : ℝ := realTrace 1

private theorem recTrace (n : ℕ) :
    realTrace (n+2)=theta*realTrace (n+1)-realTrace n := by
  let x : ℝ := ((n:ℝ)+2)*phiAngle
  let y : ℝ := (n:ℝ)*phiAngle
  have ab : (x+y)/2=((n:ℝ)+1)*phiAngle := by dsimp [x,y];ring
  have cd : (x-y)/2=phiAngle := by dsimp [x,y];ring
  have h := Real.cos_add_cos x y
  rw [ab,cd] at h
  dsimp [x,y] at h
  simp only [realTrace,theta,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,one_mul]
  linear_combination 2*h

theorem theta_quartic : theta^4+theta^3-4*theta^2-4*theta+1=0 := by
  have e0 : realTrace 0=2 := by simp [realTrace]
  have e2 : realTrace 2=theta^2-2 := by
    have h := recTrace 0
    change realTrace 2=theta*theta-realTrace 0 at h
    rw [e0] at h
    linear_combination h
  have e3 : realTrace 3=theta^3-3*theta := by
    have h := recTrace 1
    change realTrace 3=theta*realTrace 2-theta at h
    rw [e2] at h
    linear_combination h
  have e4 : realTrace 4=theta^4-4*theta^2+2 := by
    have h := recTrace 2
    change realTrace 4=theta*realTrace 3-realTrace 2 at h
    rw [e3,e2] at h
    linear_combination h
  have e5 : realTrace 5=theta^5-5*theta^3+5*theta := by
    have h := recTrace 3
    change realTrace 5=theta*realTrace 4-realTrace 3 at h
    rw [e4,e3] at h
    linear_combination h
  have endTrace : realTrace 5=1 := by
    have step : (5:ℝ)*phiAngle=Real.pi/3 := by unfold phiAngle; ring
    norm_num only [realTrace,Nat.cast_ofNat]
    rw [step,Real.cos_pi_div_three]
    norm_num
  have cosLt : Real.cos (Real.pi/3)<Real.cos phiAngle := by
    apply Real.strictAntiOn_cos
    · constructor <;> unfold phiAngle <;> linarith [Real.pi_pos]
    · constructor <;> linarith [Real.pi_pos]
    · unfold phiAngle
      linarith [Real.pi_pos]
  rw [Real.cos_pi_div_three] at cosLt
  have ne : theta-1≠0 := by
    simp only [theta,realTrace,Nat.cast_one,one_mul]
    linarith
  apply (mul_eq_zero.mp (show (theta-1)*(theta^4+theta^3-4*theta^2-4*theta+1)=0 by
    linear_combination endTrace-e5)).resolve_left ne

def tr : Nat → Quartic
  | 0 => constant 2
  | 1 => ⟨0,1,0,0⟩
  | n+2 => sub (timesT (tr (n+1))) (tr n)

theorem trace_value : ∀ n, value theta (tr n)=realTrace n
  | 0 => by simp [tr,value,constant,realTrace]
  | 1 => by simp [tr,value,theta,realTrace]
  | n+2 => by rw [tr,value_sub,value_timesT theta_quartic,trace_value (n+1),
                    trace_value n,recTrace n]

set_option maxRecDepth 100000
private theorem old_id : ∀ i : Fin 7,
    (old[i.val]?).getD (constant 0)=sub (constant 2) (tr (2*(i.val+1))) := by decide +kernel
private theorem trace_id : ∀ i : Fin 8,
    (traces[i.val]?).getD (constant 0)=tr (2*i.val) := by decide +kernel

theorem old_value (i : Fin 7) : value theta ((old[i.val]?).getD (constant 0)) =
    2-realTrace (2*(i.val+1)) := by
  rw [old_id i,value_sub,trace_value]
  simp [value,constant]

theorem trace_at (i : Fin 8) : value theta ((traces[i.val]?).getD (constant 0)) =
    realTrace (2*i.val) := by rw [trace_id i,trace_value]

#print axioms theta_quartic
#print axioms old_value
#print axioms trace_at

end Erdos132.RegularFifteenCoreCounts
