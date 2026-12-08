import SeparatedProgressions
import Mathlib.Tactic.Ring

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.MaximumCommonPrime
open A154258.SeparatedProgressions A154258.ShiftDifference

private def Rec (u : ℕ → ℕ) : Prop := ∀ j, u (j+3)+u j=17*u (j+2)+17*u (j+1)
private def linear (a j : ℕ) := Nat.fib (6*j+a)
private def square (a j : ℕ) := (Nat.fib (3*j+a))^2
def v (a b j : ℕ) := linear a j+square b j

private theorem linear_identity (i : ℕ) : Nat.fib (i+18)+Nat.fib i=
    17*Nat.fib (i+12)+17*Nat.fib (i+6) := by
  rw [show Nat.fib (i+18)=Nat.fib i*1597+Nat.fib (i+1)*2584 from Nat.fib_add i 17,
      show Nat.fib (i+12)=Nat.fib i*89+Nat.fib (i+1)*144 from Nat.fib_add i 11,
      show Nat.fib (i+6)=Nat.fib i*5+Nat.fib (i+1)*8 from Nat.fib_add i 5]
  ring

private theorem square_identity (i : ℕ) : (Nat.fib (i+9))^2+(Nat.fib i)^2=
    17*(Nat.fib (i+6))^2+17*(Nat.fib (i+3))^2 := by
  rw [show Nat.fib (i+9)=Nat.fib i*21+Nat.fib (i+1)*34 from Nat.fib_add i 8,
      show Nat.fib (i+6)=Nat.fib i*5+Nat.fib (i+1)*8 from Nat.fib_add i 5,
      show Nat.fib (i+3)=Nat.fib i*1+Nat.fib (i+1)*2 from Nat.fib_add i 2]
  ring

private theorem rec_linear (a : ℕ) : Rec (linear a) := by
  intro j
  unfold linear
  simpa only [show 6*(j+3)+a=6*j+a+18 by omega,show 6*(j+2)+a=6*j+a+12 by omega,
    show 6*(j+1)+a=6*j+a+6 by omega] using linear_identity (6*j+a)

private theorem rec_square (a : ℕ) : Rec (square a) := by
  intro j
  unfold square
  simpa only [show 3*(j+3)+a=3*j+a+9 by omega,show 3*(j+2)+a=3*j+a+6 by omega,
    show 3*(j+1)+a=3*j+a+3 by omega] using square_identity (3*j+a)

private theorem rec_v (a b : ℕ) : Rec (v a b) := by
  intro j
  have f := rec_linear a j
  have g := rec_square b j
  unfold v
  omega

private theorem rec_affine {u w : ℕ → ℕ} (a : Rec u) (b : Rec w) (h : ℕ) :
    Rec (fun j => u j+h*w j) := by
  intro j
  change (u (j+3)+h*w (j+3))+(u j+h*w j)=17*(u (j+2)+h*w (j+2))+17*(u (j+1)+h*w (j+1))
  calc
    _ = (u (j+3)+u j)+h*(w (j+3)+w j) := by ring
    _ = _ := by rw [a j,b j]; ring

private theorem equal_rec {u w : ℕ → ℕ} (a : Rec u) (b : Rec w)
    (h0 : u 0=w 0) (h1 : u 1=w 1) (h2 : u 2=w 2) (j : ℕ) : u j=w j := by
  have triple (m : ℕ) : u m=w m ∧ u (m+1)=w (m+1) ∧ u (m+2)=w (m+2) := by
    induction m with
    | zero => exact ⟨h0,h1,h2⟩
    | succ m ih =>
      have f := a m
      have g := b m
      refine ⟨ih.2.1,ih.2.2,?_⟩
      change u (m+3)=w (m+3)
      omega
  exact (triple j).1

def coords (phase : Fin 3) (position : Fin 6) : ℕ × ℕ := match phase.val,position.val with
  | 0,0 => (7,2)
  | 0,1 => (9,2)
  | 0,2 => (10,2)
  | 0,3 => (7,6)
  | 0,4 => (11,4)
  | 0,5 => (10,6)
  | 1,0 => (11,4)
  | 1,1 => (13,4)
  | 1,2 => (14,4)
  | 1,3 => (11,8)
  | 1,4 => (13,8)
  | 1,5 => (14,8)
  | 2,0 => (4,2)
  | 2,1 => (6,4)
  | 2,2 => (8,4)
  | 2,3 => (9,4)
  | 2,4 => (10,2)
  | 2,5 => (5,6)
  | _,_ => (2,2)

def stepIndex (phase : Fin 3) : ℕ := if phase.val=0 then 8 else if phase.val=1 then 12 else 7
def start (f : Fin 3) (j : ℕ) : ℕ := v (coords f 0).1 (coords f 0).2 j
def step (f : Fin 3) (j : ℕ) : ℕ := Nat.fib (6*j+stepIndex f)

theorem six_row_value (f : Fin 3) (h : Fin 6) (j : ℕ) :
    v (coords f h).1 (coords f h).2 j=start f j+h.val*step f j := by
  have table : ∀ g : Fin 3, ∀ k : Fin 6, ∀ t : Fin 3,
      v (coords g k).1 (coords g k).2 t.val=start g t.val+k.val*step g t.val := by decide +kernel
  exact equal_rec (rec_v _ _) (rec_affine (rec_v (coords f 0).1 (coords f 0).2)
    (rec_linear (stepIndex f)) h.val) (table f h 0) (table f h 1) (table f h 2) j

private theorem parity_step (a : ℕ) : Nat.fib (a+3)%2=Nat.fib a%2 := by
  have e : Nat.fib (a+3)=Nat.fib a*1+Nat.fib (a+1)*2 := Nat.fib_add a 2
  omega

private theorem parity (k a : ℕ) : Nat.fib (3*k+a)%2=Nat.fib a%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3*(k+1)+a=(3*k+a)+3 by omega,parity_step,ih]

theorem six_row_eligible (f : Fin 3) (h : Fin 6) (j : ℕ) :
    Eligible (6*j+(coords f h).1) (3*j+(coords f h).2) := by
  have table : ∀ g : Fin 3, ∀ k : Fin 6, let z:=coords g k
      2≤z.1 ∧ 2≤z.2 ∧ (Nat.fib z.1%2=1 ∨ Nat.fib z.2%2=1) := by decide +kernel
  obtain ⟨a,b,c⟩ := table f h
  have e : Nat.fib (6*j+(coords f h).1)%2=Nat.fib (coords f h).1%2 := by
    rw [show 6*j=3*(2*j) by omega,parity]
  have y := parity j (coords f h).2
  refine ⟨by omega,by omega,?_⟩
  rcases c with l|r
  · exact Or.inl (Nat.odd_iff.mpr (e.trans l))
  · exact Or.inr (Nat.odd_iff.mpr (y.trans r))

/-- Every one of the six complete inputs has this same genuine odd prime; all parameters are free. -/
theorem six_genuine (f : Fin 3) (j p : ℕ) (prime : p.Prime) (odd : Odd p) (h : Fin 6) :
    Witness (p+start f j+h.val*step f j) p := by
  let s:=6*j+(coords f h).1
  let t:=3*j+(coords f h).2
  have eq : shift s t=start f j+h.val*step f j := six_row_value f h j
  exact ⟨prime,odd,shift s t,⟨s,t,six_row_eligible f h j,rfl⟩,by omega⟩

#print axioms six_row_value
#print axioms six_row_eligible
#print axioms six_genuine
end A154258.MaximumCommonPrime
