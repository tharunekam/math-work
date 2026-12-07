module
prelude
public import QuartetIntrinsic
public import Init.Omega
import Init.RCases
import Init.ByCases
@[expose] public section
namespace SunA154258.QuartetCore
open SunA154258.HardRectangle

private theorem monotone (i j : Nat) (h : i ≤ j) : fastFib i ≤ fastFib j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    apply Nat.le_trans ih
    rename_i z
    cases z with
    | zero => decide
    | succ z => change fastFib (z+1) ≤ fastFib z + fastFib (z+1); omega

theorem parity_pair (q : Nat) :
    fastFib (3*q)%2=0 ∧ fastFib (3*q+1)%2=1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have h2 := fstep (3*q)
    have h3 := fstep (3*q+1)
    have h4 := fstep (3*q+2)
    change fastFib (3*q+3)=fastFib (3*q+1)+fastFib (3*q+2) at h3
    change fastFib (3*q+4)=fastFib (3*q+2)+fastFib (3*q+3) at h4
    rw [show 3*(q+1)=3*q+3 by omega]
    change fastFib (3*q+3)%2=0 ∧ fastFib (3*q+4)%2=1
    omega

theorem parity_three (v : Nat) : fastFib v%2=1 ↔ v%3≠0 := by
  let q := v/3
  have pair := parity_pair q
  have sum := fstep (3*q)
  have split : v=3*q ∨ v=3*q+1 ∨ v=3*q+2 := by dsimp [q]; omega
  rcases split with hv|hv|hv <;> rw [hv] <;> omega

def Shift (s t : Nat) : Nat := fastFib s+fastFib t*fastFib t

def Witness (P : Nat → Prop) (n K q s t : Nat) : Prop :=
  P q ∧ q%2=1 ∧ 2≤s ∧ 2≤t ∧ s≤K ∧ t≤K ∧
  (fastFib s%2=1 ∨ fastFib t%2=1) ∧ q+Shift s t=n

def Isolated (P : Nat → Prop) (p D : Nat) : Prop :=
  ∀ d c q : Nat, d≤D → c≤D → P q → q+c=p+d → q=p ∧ c=d

private theorem bounded_shift {s t m : Nat} (hs : s≤m) (ht : t≤m) :
    Shift s t ≤ Shift m m :=
  Nat.add_le_add (monotone _ _ hs)
    (Nat.mul_le_mul (monotone _ _ ht) (monotone _ _ ht))

/-- At and above the square, the entire box has exactly the Fibonacci offsets.
The iff identifies the prime and both indices of every witness. -/
theorem square_spectrum {P : Nat → Prop} {r p D j q s t : Nat}
    (hp : P p) (ho : p%2=1)
    (iso : Isolated P p D) (room : Shift (r+5) (r+5) ≤ D)
    (within : fastFib (r+5)*fastFib (r+5)+j≤D) :
    Witness P (p+(fastFib (r+5)*fastFib (r+5)+j)) (r+5) q s t ↔
    q=p ∧ t=r+5 ∧ 2≤s ∧ s≤r+5 ∧ j=fastFib s ∧ (s%3≠0 ∨ (r+5)%3≠0) := by
  constructor
  · intro h
    obtain ⟨hq,_,hs,_,hsK,htK,par,eq⟩ := h
    obtain ⟨qp,same⟩ := iso _ _ _ within (Nat.le_trans (bounded_shift hsK htK) room) hq eq
    unfold Shift at same
    have target : t=r+5 := by
      by_cases low : t≤r+4
      · have gap := gap_strict (s := s) (show s≤2*r+7 by omega) low
        omega
      · omega
    rw [target] at same par
    exact ⟨qp,target,hs,hsK,by omega,par.imp (parity_three _).mp (parity_three _).mp⟩
  · rintro ⟨rfl,rfl,hs,hsK,rfl,par⟩
    exact ⟨hp,ho,hs,by omega,hsK,Nat.le_refl _,par.imp (parity_three _).mpr
      (parity_three _).mpr,by unfold Shift; omega⟩

/-- The zero offset first enters at the larger height and has one winning triple. -/
theorem first_spectrum {P : Nat → Prop} {r p D q s t : Nat}
    (hp : P p) (ho : p%2=1)
    (iso : Isolated P p D) (room : Shift (2*r+8) (2*r+8) ≤ D)
    (within : fastFib (r+5)*fastFib (r+5)≤D) :
    Witness P (p+fastFib (r+5)*fastFib (r+5)) (2*r+8) q s t ↔
    q=p ∧ s=2*r+8 ∧ t=r+3 := by
  constructor
  · intro h
    obtain ⟨hq,_,hs,ht,hsK,htK,_,eq⟩ := h
    obtain ⟨qp,same⟩ := iso _ _ _ within (Nat.le_trans (bounded_shift hsK htK) room) hq eq
    exact ⟨qp,first_unique hs ht hsK same⟩
  · rintro ⟨rfl,rfl,rfl⟩
    have par : (2*r+8)%3≠0 ∨ (r+3)%3≠0 := by omega
    exact ⟨hp,ho,by omega,by omega,Nat.le_refl _,by omega,
      par.imp (parity_three _).mpr (parity_three _).mpr,
      by unfold Shift; rw [square_split]⟩

#print axioms square_spectrum
#print axioms first_spectrum
end SunA154258.QuartetCore
