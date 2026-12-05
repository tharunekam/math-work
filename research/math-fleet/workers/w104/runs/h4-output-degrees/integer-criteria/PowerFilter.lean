prelude
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas
import Init.RCases

namespace A401119.PowerFilter
open Lean.Grind
variable {R : Type} [CommRing R]

def squareIter (x : R) : Nat → R
  | 0 => x
  | k+1 => (squareIter x k)^2

def powerOfTwo (R : Type) [CommRing R] : Nat → R
  | 0 => 1
  | k+1 => 2*powerOfTwo R k

theorem principalUnit (u : R) (k : Nat) :
    ∃ v : R, squareIter (1+2*u) k=1+(2*powerOfTwo R k)*v := by
  induction k with
  | zero => exact ⟨u, by simp [squareIter,powerOfTwo]; grind⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v+powerOfTwo R k*v^2, ?_⟩
    rw [squareIter,powerOfTwo,hv]
    grind

theorem twiceElement (u : R) (k : Nat) :
    ∃ v : R, squareIter (2*u) k=(2*powerOfTwo R k)*v := by
  induction k with
  | zero => exact ⟨u, by simp [squareIter,powerOfTwo]; grind⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨powerOfTwo R k*v^2, ?_⟩
    rw [squareIter,powerOfTwo,hv]
    grind

theorem distinguishes (u v : R) (k : Nat) (h : 2*powerOfTwo R k=0) :
    squareIter (1+2*u) k=1 ∧ squareIter (2*v) k=0 := by
  obtain ⟨x,hx⟩ := principalUnit u k
  obtain ⟨y,hy⟩ := twiceElement v k
  rw [h] at hx hy
  refine ⟨?_,?_⟩ <;> grind

#print axioms distinguishes
end A401119.PowerFilter
