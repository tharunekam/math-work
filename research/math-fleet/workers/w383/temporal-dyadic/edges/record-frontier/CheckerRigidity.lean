prelude
import FirstDefect
import Init.Omega

namespace Rule30CheckerRigidity

def Swing (x : Nat → Bool) : Prop := ∀t,x (t+1)= !x t

def AlternatingTail (R : Nat → Nat → Bool) : Prop :=
  ∀i,0<i → R (i+1) 0= !R i 0

structure Law (R : Nat → Nat → Bool) : Prop where
  edge : ∀t,R 0 t=true
  first : Swing (R 1)
  tick : ∀j t,R (j+2) (t+1)=(R (j+2) t ^^ (R (j+1) t || R j t))

private theorem opposed {x y : Nat → Bool} (hx : Swing x) (hy : Swing y)
    (start : y 0= !x 0) (t : Nat) : y t= !x t := by
  induction t with
  | zero => exact start
  | succ t ih => rw [hx,hy,ih]

private theorem equal {x y : Nat → Bool} (hx : Swing x) (hy : Swing y)
    (start : x 0=y 0) (t : Nat) : x t=y t := by
  induction t with
  | zero => exact start
  | succ t ih => rw [hx,hy,ih]

/-- Every column through the first spatially equal pair still toggles each tick. -/
theorem swinging_prefix (R : Nat → Nat → Bool) (law : Law R) (k : Nat)
    (prior : ∀i,0<i → i<k → R (i+1) 0= !R i 0) (j : Nat) :
    0<j → j≤k+1 → Swing (R j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro pos bound
    cases j with
    | zero => omega
    | succ a =>
      cases a with
      | zero => exact law.first
      | succ a =>
        cases a with
        | zero =>
          intro t
          rw [law.tick 0,law.edge] <;> simp
        | succ a =>
          have h0:=ih (a+1) (by omega) (by omega) (by omega)
          have h1:=ih (a+2) (by omega) (by omega) (by omega)
          have both:=opposed h0 h1 (prior (a+1) (by omega) (by omega))
          intro t
          rw [law.tick (a+1),both t]
          cases R (a+1) t <;> simp

private theorem end_bits (x : Rule30FirstDefect.Packet) :
    (Rule30FirstDefect.run 16 x).c5≠x.c5 := by
  intro bad
  have h:=Rule30FirstDefect.exact x
  simp [Rule30FirstDefect.check,bad] at h

/-- If the first spatial equality is at k,k+1, the column at k+6 differs
at lag 16, independently of all remaining initial bits. -/
theorem after_first (R : Nat → Nat → Bool) (law : Law R) (k : Nat) (pos : 0<k)
    (prior : ∀i,0<i → i<k → R (i+1) 0= !R i 0)
    (same : R k 0=R (k+1) 0) : R (k+6) 16≠R (k+6) 0 := by
  have a:=swinging_prefix R law k prior k pos (by omega)
  have b:=swinging_prefix R law k prior (k+1) (by omega) (by omega)
  have sr:=Rule30FirstDefect.sample_run R law.tick k (equal a b same) b 0 16
  have h:=end_bits (Rule30FirstDefect.sample R k 0)
  rw [←sr] at h
  exact h

private theorem complementary (a b : Bool) (h : a≠b) : b= !a := by
  cases a <;> cases b <;> first | rfl | exact False.elim (h rfl)

theorem of_return16 (R : Nat → Nat → Bool) (law : Law R)
    (ret : ∀j,R j 16=R j 0) : AlternatingTail R := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro pos
    apply complementary
    intro same
    exact after_first R law k pos (fun i hi lt=>ih i lt hi) same (ret (k+6))

private theorem even_return (x : Nat → Bool) (hx : Swing x) (n : Nat) : x (2*n)=x 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega,hx,hx,Bool.not_not,ih]

theorem all_even (R : Nat → Nat → Bool) (law : Law R) (tail : AlternatingTail R)
    (n j : Nat) : R j (2*n)=R j 0 := by
  cases j with
  | zero => rw [law.edge,law.edge]
  | succ j =>
    apply even_return
    exact swinging_prefix R law (j+1) (fun i hi _=>tail i hi) (j+1) (by omega) (by omega)

/-- The complete normalized half-infinite orbit returns at lag 16 precisely
for the two alternating tails. Their temporal period is already two. -/
theorem return16_iff (R : Nat → Nat → Bool) (law : Law R) :
    (∀j,R j 16=R j 0) ↔ AlternatingTail R :=
  ⟨of_return16 R law,fun tail j=>all_even R law tail 8 j⟩

end Rule30CheckerRigidity
#print axioms Rule30CheckerRigidity.swinging_prefix
#print axioms Rule30CheckerRigidity.after_first
#print axioms Rule30CheckerRigidity.of_return16
#print axioms Rule30CheckerRigidity.all_even
#print axioms Rule30CheckerRigidity.return16_iff
