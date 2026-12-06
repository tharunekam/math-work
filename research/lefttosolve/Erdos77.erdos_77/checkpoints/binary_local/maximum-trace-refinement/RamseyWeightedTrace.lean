prelude
import BinaryFibers
import Init.Data.Nat.Lemmas
import Init.Data.AC

namespace Erdos77WeightedTraces

open Erdos77Binary (Cube)

/-- Sum over masks with weight a for every excluded index and b for every
included index. -/
def weigh (a b : Nat) : (n : Nat) → (Cube n → Nat) → Nat
  | 0,F => F ()
  | n+1,F => a * weigh a b n (fun x => F (false,x)) + b * weigh a b n (fun x => F (true,x))

/-- The subset zeta transform. A mask T receives the sum of all trace
multiplicities whose masks are contained in T. -/
def facePopulation : (n : Nat) → (Cube n → Nat) → Cube n → Nat
  | 0,F,_ => F ()
  | n+1,F,(false,t) => facePopulation n (fun x => F (false,x)) t
  | n+1,F,(true,t) => facePopulation n (fun x => F (false,x)+F (true,x)) t

def ones : (n : Nat) → Cube n → Nat
  | 0,_ => 0
  | n+1,(false,t) => ones n t
  | n+1,(true,t) => ones n t+1

theorem weigh_add (n a b : Nat) (F H : Cube n → Nat) :
    weigh a b n (fun x => F x+H x) = weigh a b n F + weigh a b n H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weigh,ih,Nat.mul_add]
    omega

theorem weigh_scale (n a b c : Nat) (F : Cube n → Nat) :
    weigh a b n (fun x => c*F x) = c*weigh a b n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weigh,ih,Nat.mul_add]
    ac_rfl

theorem weigh_mono (n a b : Nat) {F H : Cube n → Nat} (h : ∀ x, F x ≤ H x) :
    weigh a b n F ≤ weigh a b n H := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih (fun x => h (false,x))))
      (Nat.mul_le_mul_left _ (ih (fun x => h (true,x))))

/-- Each trace J is counted with total covering weight (a+b) per index
outside J and b per index in J. -/
theorem weighted_faces (n a b : Nat) (F : Cube n → Nat) :
    weigh a b n (facePopulation n F) = weigh (a+b) b n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weigh,facePopulation,ih,weigh_add,Nat.mul_add,Nat.add_mul]
    omega

theorem weigh_powers (n a b c : Nat) :
    weigh a b n (fun x => c^(ones n x)) = (a+b*c)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [weigh,ones,Nat.pow_succ',weigh_scale,ih,Nat.add_mul]
    ac_rfl

theorem weigh_one (n a b : Nat) :
    weigh a b n (fun _ => 1) = (a+b)^n := by
  simpa only [Nat.one_pow,Nat.mul_one] using weigh_powers n a b 1

/-- A weighted maximum-clique trace distribution bound. Its only
structural input is a simultaneous cap on every trace face. -/
theorem distribution (m k q : Nat) (positive : 0<q) (F : Cube m → Nat)
    (h : ∀ T, q^k*(1+facePopulation m F T) ≤ (q+1)^(k+ones m T)) :
    q^k*((q*q)^m+weigh (q*q) 1 m F) ≤ (q+1)^k*(q*q+q)^m := by
  let a := q*q-1
  have add : a+1=q*q := by
    have : 0<q*q := Nat.mul_pos positive positive
    dsimp [a]; omega
  have b := weigh_mono m a 1 h
  simp only [Nat.pow_add, weigh_scale, weigh_add, weigh_one, weighted_faces, weigh_powers,
    Nat.one_mul, add] at b
  rw [show a+(q+1)=q*q+q by omega] at b
  exact b

end Erdos77WeightedTraces

#print axioms Erdos77WeightedTraces.weigh_add
#print axioms Erdos77WeightedTraces.weigh_scale
#print axioms Erdos77WeightedTraces.weigh_mono
#print axioms Erdos77WeightedTraces.weighted_faces
#print axioms Erdos77WeightedTraces.weigh_powers
#print axioms Erdos77WeightedTraces.weigh_one
#print axioms Erdos77WeightedTraces.distribution
