prelude
import Init.Omega
import Init.Data.Nat.Div.Lemmas
import Init.Data.Nat.Bitwise.Basic

namespace Erdos77LexCheck

def U (a : Nat) := (a-1)*(a-2)/2
def f (a : Nat) := a-3
def V (a b : Nat) := a*b+(a-1)*(b-1)+(b-1)*f a+(a-1)*f b+U a*U b

def point (mask i t : Nat) := if mask.testBit i then 3+t else 2
def diff (k : Nat) (F : Nat → Int) (t : Nat) : Int :=
  match k with
  | 0 => F t
  | k+1 => diff k F (t+1)-diff k F t

def polynomial (mask a b c d : Nat) : Int :=
  let i:=point mask 0 a
  let j:=point mask 1 b
  let k:=point mask 2 c
  let l:=point mask 3 d
  (V (i*k) (j*l):Int)-(V i j:Int)*(V k l:Int)

def coefficient (mask i j k l : Nat) : Int :=
  diff i (fun a => diff j (fun b => diff k (fun c => diff l (polynomial mask a b c) 0) 0) 0) 0

def allBelow (n : Nat) (P : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | n+1 => P n && allBelow n P

theorem below_checked {n : Nat} {P : Nat → Bool} (ok : allBelow n P=true) {i : Nat} (hi : i<n) : P i=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last,tail⟩:=Bool.and_eq_true_iff.mp ok
    by_cases same:i=n
    · exact same ▸ last
    · exact ih tail (by omega)

def width (mask i : Nat) := if mask.testBit i then 3 else 1
def checked : Bool :=
  allBelow 16 (fun mask => allBelow (width mask 0) (fun i => allBelow (width mask 1) (fun j =>
    allBelow (width mask 2) (fun k => allBelow (width mask 3) (fun l => decide (0<coefficient mask i j k l))))))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem all_coefficients_checked : checked=true := by decide

/-- All 256 active mixed forward differences in the certificate for the
polynomial part of the Ramsey-recurrence surrogate are strictly positive. -/
theorem coefficient_positive {mask i j k l : Nat} (hm : mask<16) (hi : i<width mask 0) (hj : j<width mask 1)
    (hk : k<width mask 2) (hl : l<width mask 3) : 0<coefficient mask i j k l := by
  have h:=below_checked (below_checked (below_checked (below_checked (below_checked all_coefficients_checked hm) hi) hj) hk) hl
  exact of_decide_eq_true h

/-- A quadratic sequence with nonnegative initial value and nonnegative
first two forward differences is nonnegative at every natural index. -/
theorem quadratic_nonnegative (F : Nat → Int) (third : ∀i,diff 3 F i=0)
    (h₀ : 0≤diff 0 F 0) (h₁ : 0≤diff 1 F 0) (h₂ : 0≤diff 2 F 0) (n : Nat) : 0≤F n := by
  have step (k : Nat) (i : Nat) : diff (k+1) F i=diff k F (i+1)-diff k F i := rfl
  have sec (i : Nat) : 0≤diff 2 F i := by
    induction i with
    | zero => exact h₂
    | succ i ih => have h:=third i; rw [step 2 i] at h; omega
  have fir (i : Nat) : 0≤diff 1 F i := by
    induction i with
    | zero => exact h₁
    | succ i ih => have h:=sec i; rw [step 1 i] at h; omega
  have val (i : Nat) : 0≤diff 0 F i := by
    induction i with
    | zero => exact h₀
    | succ i ih => have h:=fir i; rw [step 0 i] at h; omega
  exact val n

end Erdos77LexCheck

#print axioms Erdos77LexCheck.all_coefficients_checked
#print axioms Erdos77LexCheck.coefficient_positive
#print axioms Erdos77LexCheck.quadratic_nonnegative
