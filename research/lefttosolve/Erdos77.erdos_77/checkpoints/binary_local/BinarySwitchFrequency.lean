prelude
import BinarySwitchGram

namespace Erdos77BinarySwitch
open Erdos77Binary

def corr (t : Nat) (u v w : Cube (dim t)) : Int :=
  total (dim t) (fun x => entry t u x * entry t v x * entry t w x)

private theorem swap (n m : Nat) (f : Cube n → Cube m → Int) :
    total n (fun x => total m (f x)) = total m (fun y => total n (fun x => f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total n (fun x => total m (f (false,x))) + total n (fun x => total m (f (true,x))) = _
    rw [ih,ih,←sum_add]
    rfl

private theorem fixed (n : Nat) (c : Int) : total n (fun _ => c) = c*(2:Int)^n := by
  have h := sum_scale n c (fun _ => 1)
  simpa only [Int.mul_one,total_one] using h

/-- At every distinct pair, the signed triple correlations cancel over all third rows. -/
theorem sum_correlations_zero (t : Nat) (u v : Cube (dim t)) (hne : u≠v) :
    total (dim t) (corr t u v) = 0 := by
  let n:=dim t
  have col (x : Cube n) : total n (fun w => entry t w x)=(2:Int)^t :=
    (congrArg (total n) (funext (fun w => entry_symm t w x))).trans (full_row_sum t x)
  have inner (x : Cube n) : total n (fun w => entry t u x * entry t v x * entry t w x) =
      (2:Int)^t * (entry t u x * entry t v x) := by
    rw [sum_scale,col,Int.mul_comm]
  change total n (fun w => total n (fun x => entry t u x * entry t v x * entry t w x))=0
  rw [swap,funext inner,sum_scale,full_gram_offdiag t u v hne,Int.mul_zero]

theorem corr_two_values (t : Nat) (u v w : Cube (dim t)) :
    corr t u v w = (2:Int)^t ∨ corr t u v w = -((2:Int)^t) := by
  unfold corr
  rw [triple_correlation]
  cases ((quadratic t u ^^ quadratic t v) ^^ quadratic t w) <;>
    cases quadratic t (add (dim t) (add (dim t) u v) w) <;> simp [phase]

private noncomputable def bit (P : Prop) : Int := @ite Int P (Classical.propDecidable P) 1 0

/-- Exactly half of all third rows give each possible correlation sign at any fixed pair.
The two repeated third-row choices both have positive sign. -/
theorem half_positive (t : Nat) (u v : Cube (dim t)) (hne : u≠v) :
    2*mass (dim t) (fun w => corr t u v w=(2:Int)^t)=(2:Int)^(dim t) := by
  let g := (2:Int)^t
  have gp : 0<g := Int.pow_pos (by decide)
  have pt (w : Cube (dim t)) : g*(2*bit (corr t u v w=g))=corr t u v w+g := by
    rcases corr_two_values t u v w with pos|neg
    · change corr t u v w = g at pos
      rw [pos]
      simp [bit,Int.mul_comm]
      omega
    · change corr t u v w = -g at neg
      have ne : -g ≠ g := by omega
      rw [neg]
      simp [bit,ne]
      omega
  have h := congrArg (total (dim t)) (funext pt)
  rw [sum_scale,sum_scale,sum_add,sum_correlations_zero t u v hne,fixed,Int.zero_add] at h
  apply Int.eq_of_mul_eq_mul_left (a:=g) (by omega)
  exact h

theorem repeated_positive (t : Nat) (u v : Cube (dim t)) :
    corr t u v u=(2:Int)^t ∧ corr t u v v=(2:Int)^t := by
  have l (x : Cube (dim t)) : entry t u x * entry t v x * entry t u x = entry t v x := by
    rcases entry_sign t u x with a|a <;> rcases entry_sign t v x with b|b <;> rw [a,b] <;> rfl
  have r (x : Cube (dim t)) : entry t u x * entry t v x * entry t v x = entry t u x := by
    rcases entry_sign t u x with a|a <;> rcases entry_sign t v x with b|b <;> rw [a,b] <;> rfl
  unfold corr
  rw [funext l,funext r,full_row_sum,full_row_sum]
  exact ⟨rfl,rfl⟩

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.sum_correlations_zero
#print axioms Erdos77BinarySwitch.corr_two_values
#print axioms Erdos77BinarySwitch.half_positive
#print axioms Erdos77BinarySwitch.repeated_positive
