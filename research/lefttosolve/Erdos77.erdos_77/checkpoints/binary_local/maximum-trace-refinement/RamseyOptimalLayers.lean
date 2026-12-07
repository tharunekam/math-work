import RamseyHalfTraceModel
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos77HalfTrace

/-- Compare neighboring actual integer layers without dividing by a binomial. -/
private theorem backward (k j t w : ℕ) (side : (k+j+1)*(j+1-t)≤(j+1)^2)
    (next : w*(j+1).choose t < (k+(j+1)).choose (j+1)) :
    w*j.choose t < (k+j).choose j := by
  have c := Nat.choose_mul_succ_eq j t
  have b := Nat.add_one_mul_choose_eq (k+j) j
  rw [show k+j+1=k+(j+1) by omega] at b
  by_contra! bad
  have lower := Nat.mul_le_mul_right ((j+1)^2) bad
  have upper := Nat.mul_le_mul_left ((k+j).choose j) side
  by_cases empty : j+1-t=0
  · rw [empty,Nat.mul_zero] at c
    have z : j.choose t=0 := by
      rcases Nat.mul_eq_zero.mp c with z|z
      · exact z
      · omega
    rw [z,Nat.mul_zero] at bad
    have pos := Nat.choose_pos (show j≤k+j by omega)
    omega
  · have strict := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right next (show 0<j+1 by omega))
        (show 0<j+1-t by omega)
    have left : ((w*(j+1).choose t)*(j+1))*(j+1-t)=(w*j.choose t)*(j+1)^2 := by
      calc
        _ = w*((j+1).choose t*(j+1-t))*(j+1) := by ring
        _ = _ := by rw [← c]; ring
    have right : ((k+(j+1)).choose (j+1)*(j+1))*(j+1-t) =
        (k+j).choose j*((k+j+1)*(j+1-t)) := by
      rw [← b]
      ring
    rw [left,right] at strict
    omega

private theorem forward (k j t w : ℕ) (side : (j+1)^2≤(k+j+1)*(j+1-t))
    (prev : w*j.choose t < (k+j).choose j) :
    w*(j+1).choose t < (k+(j+1)).choose (j+1) := by
  have c := Nat.choose_mul_succ_eq j t
  have b := Nat.add_one_mul_choose_eq (k+j) j
  rw [show k+j+1=k+(j+1) by omega] at b
  by_contra! bad
  have lower := Nat.mul_le_mul_right ((k+j+1)*(j+1-t)) bad
  have upper := Nat.mul_le_mul_left ((k+(j+1)).choose (j+1)) side
  have strict := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right prev (show 0<j+1 by omega))
    (show 0<k+j+1 by omega)
  have left : ((w*j.choose t)*(j+1))*(k+j+1) =
      (w*(j+1).choose t)*((k+j+1)*(j+1-t)) := by
    calc
      _ = w*(j.choose t*(j+1))*(k+j+1) := by ring
      _ = _ := by rw [c]; ring
  have right : ((k+j).choose j*(j+1))*(k+j+1) =
      (k+(j+1)).choose (j+1)*(j+1)^2 := by
    calc
      _ = ((k+(j+1))*(k+j).choose j)*(j+1) := by ring
      _ = _ := by rw [b]; ring
  rw [left,right] at strict
  omega

/-- At odd index 2t+1, the penultimate face controls every multiplicity.
The conclusion includes faces narrower than a trace. -/
theorem penultimate_controls (t w : ℕ) (ht : 0<t)
    (seed : w*(2*t-1).choose t < ((2*t+1)+(2*t-1)).choose (2*t-1))
    (j : ℕ) (hj : j≤2*t) : w*j.choose t < ((2*t+1)+j).choose j := by
  by_cases small : j<t
  · rw [Nat.choose_eq_zero_of_lt small,Nat.mul_zero]
    exact Nat.choose_pos (by omega)
  by_cases before : j≤2*t-1
  · suffices spread : ∀ d i : ℕ, i+d=2*t-1 → t≤i →
          w*i.choose t<((2*t+1)+i).choose i by
      exact spread (2*t-1-j) j (by omega) (by omega)
    intro d
    induction d with
    | zero =>
      intro i h _
      have eq : i=2*t-1 := by omega
      simpa only [eq] using seed
    | succ d ih =>
      intro i h hi
      apply backward
      · have hx := Nat.sub_add_cancel (show t≤i+1 by omega)
        have rescale := congrArg (fun z : ℕ => ((2*t+1)+i+1)*z) hx
        have upper := Nat.mul_le_mul_left (t+1) (show i+1+1≤2*t by omega)
        nlinarith only [rescale,upper]
      · exact ih (i+1) (by omega) (by omega)
  · have eq : j=(2*t-1)+1 := by omega
    rw [eq]
    apply forward _ _ _ _ ?_ seed
    let i := 2*t-1
    change (i+1)^2≤((2*t+1)+i+1)*(i+1-t)
    have h : i+1=2*t := by dsimp [i]; omega
    rw [h,show (2*t+1)+i+1=(2*t+1)+(i+1) by omega,h,
      show 2*t-t=t by omega]
    nlinarith

/-- The largest integer label count allowed by the penultimate face is
also feasible on all other faces of the half-trace model. -/
theorem optimal_integer_labels (t : ℕ) (ht : 0<t) :
    let a := (2*t-1).choose t
    let b := ((2*t+1)+(2*t-1)).choose (2*t-1)
    let w := (b-1)/a
    (b-a≤a*w) ∧ ∀ j≤2*t, w*j.choose t<((2*t+1)+j).choose j := by
  dsimp only
  let a := (2*t-1).choose t
  let b := ((2*t+1)+(2*t-1)).choose (2*t-1)
  have ha : 0<a := Nat.choose_pos (by omega)
  have hb : 0<b := Nat.choose_pos (by omega)
  have hd := Nat.mod_add_div (b-1) a
  have hm := Nat.mod_lt (b-1) ha
  constructor
  · change b-a≤a*((b-1)/a)
    omega
  · apply penultimate_controls t _ ht
    change (b-1)/a*a<b
    rw [Nat.mul_comm]
    omega

end Erdos77HalfTrace

#print axioms Erdos77HalfTrace.penultimate_controls
#print axioms Erdos77HalfTrace.optimal_integer_labels
