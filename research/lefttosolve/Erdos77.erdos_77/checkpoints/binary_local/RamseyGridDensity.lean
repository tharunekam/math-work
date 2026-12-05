import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Grid

/-- The union bound on a collision in t independent draws, written as
a division-free falling-factorial inequality. -/
theorem falling_collision (N t : ℕ) (room : t≤N) :
    N^(t+1)≤N*N.descFactorial t+t.choose 2*N^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have old : t≤N:=by omega
    have step:=Nat.mul_le_mul_left N (ih old)
    rw [Nat.pow_succ N t] at step
    have monotone:=Nat.mul_le_mul_left t (Nat.mul_le_mul_left N (Nat.descFactorial_le_pow N t))
    have split : N*(N-t)*N.descFactorial t+N*t*N.descFactorial t=N*N*N.descFactorial t :=
      calc
        _ = N*((N-t)+t)*N.descFactorial t := by ring
        _ = _ := by rw [Nat.sub_add_cancel old]
    rw [Nat.pow_succ N (t+1),Nat.pow_succ N t,Nat.descFactorial_succ,Nat.choose_succ_succ t 1,Nat.choose_one_right]
    nlinarith only [step,monotone,split]

/-- When n dominates twice the number of possible collisions,
at least half of all ordered t-tuples are injective. -/
theorem falling_half (N t : ℕ) (pos : 0<N) (room : t≤N) (many : 2*t.choose 2≤N) :
    N^t≤2*N.descFactorial t := by
  have e:=falling_collision N t room
  rw [Nat.pow_succ] at e
  have twice:=Nat.mul_le_mul_left 2 e
  have small:=Nat.mul_le_mul_right (N^t) many
  apply Nat.le_of_mul_le_mul_left (c:=N) _ pos
  nlinarith only [twice,small]

theorem transversal_density (N M t : ℕ) (np:0<N) (mp:0<M) (rN:t≤N) (rM:t≤M)
    (bigN : 2*t.choose 2≤N) (bigM : 2*t.choose 2≤M) :
    (N*M)^t≤4*(N.descFactorial t*M.descFactorial t) := by
  calc
    (N*M)^t=N^t*M^t := Nat.mul_pow _ _ _
    _ ≤ (2*N.descFactorial t)*(2*M.descFactorial t) :=
      Nat.mul_le_mul (falling_half N t np rN bigN) (falling_half M t mp rM bigM)
    _ = _ := by ring

end Erdos77Grid

#print axioms Erdos77Grid.falling_collision
#print axioms Erdos77Grid.falling_half
#print axioms Erdos77Grid.transversal_density
