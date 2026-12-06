import Init

namespace Rule30ThueGreen

/-- Coefficient of X^i in (1+X+X²)^q over F₂, extended by zero to negative i. -/
def green : Nat → Int → Bool
  | 0,i => decide (i=0)
  | q+1,i => green q i ^^ (green q (i-1) ^^ green q (i-2))

private theorem cancel (a b c d e : Bool) :
    ((a ^^ (b ^^ c)) ^^ ((b ^^ (c ^^ d)) ^^ (c ^^ (d ^^ e)))) =
      (a ^^ (c ^^ e)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem two_ticks (q : Nat) (i : Int) :
    green (q+2) i = (green q i ^^ (green q (i-2) ^^ green q (i-4))) := by
  simp only [green,show i-1-1=i-2 by omega,show i-1-2=i-3 by omega,
    show i-2-1=i-3 by omega,show i-2-2=i-4 by omega]
  exact cancel _ _ _ _ _

theorem dilate (q : Nat) (i : Int) :
    green (2*q) (2*i)=green q i ∧ green (2*q) (2*i+1)=false := by
  induction q generalizing i with
  | zero =>
    have even : 2*i=0 ↔ i=0 := by omega
    have odd : 2*i+1≠0 := by omega
    simp [green,even,odd]
  | succ q ih =>
    rw [show 2*(q+1)=2*q+2 by omega,two_ticks,two_ticks]
    rw [show 2*i-2=2*(i-1) by omega,show 2*i-4=2*(i-2) by omega,
      show 2*i+1-2=2*(i-1)+1 by omega,show 2*i+1-4=2*(i-2)+1 by omega]
    rw [(ih i).1,(ih (i-1)).1,(ih (i-2)).1,(ih i).2,(ih (i-1)).2,(ih (i-2)).2]
    exact ⟨rfl,rfl⟩

theorem odd_row (q : Nat) (i : Int) :
    green (2*q+1) (2*i)=(green q i ^^ green q (i-1)) ∧
    green (2*q+1) (2*i+1)=green q i := by
  simp only [green,show 2*i-1=2*(i-1)+1 by omega,show 2*i-2=2*(i-1) by omega,
    show 2*i+1-1=2*i by omega,show 2*i+1-2=2*(i-1)+1 by omega,
    (dilate q i).1,(dilate q i).2,(dilate q (i-1)).1,(dilate q (i-1)).2]
  cases green q i <;> cases green q (i-1) <;> decide

theorem central (n : Nat) : green n (n:Int)=true := by
  by_cases z : n=0
  · subst n; decide
  · let q:=n/2
    have less : q<n := by dsimp [q]; omega
    have old:=central q
    by_cases e : n=2*q
    · have h : (n:Int)=2*(q:Int) := by omega
      calc
        green n (n:Int)=green (2*q) (2*(q:Int)) := by rw [h,e]
        _=true := (dilate q (q:Int)).1.trans old
    · have f : n=2*q+1 := by dsimp [q] at e ⊢; omega
      have h : (n:Int)=2*(q:Int)+1 := by omega
      calc
        green n (n:Int)=green (2*q+1) (2*(q:Int)+1) := by rw [h,f]
        _=true := (odd_row q (q:Int)).2.trans old
termination_by n
decreasing_by exact less

/-- Coefficient of X^i in the sum of the first q whole Green polynomials. -/
def cumulative : Nat → Int → Bool
  | 0,_ => false
  | q+1,i => cumulative q i ^^ green q i

theorem double_sum (q : Nat) (i : Int) :
    cumulative (2*q) (2*i)=cumulative q (i-1) ∧
    cumulative (2*q) (2*i+1)=cumulative q i := by
  induction q generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ q ih =>
    rw [show 2*(q+1)=2*q+1+1 by omega]
    simp only [cumulative,(ih i).1,(ih i).2,(dilate q i).1,(dilate q i).2,
      (odd_row q i).1,(odd_row q i).2]
    cases cumulative q (i-1) <;> cases cumulative q i <;>
      cases green q i <;> cases green q (i-1) <;> decide

def phase (q : Nat) := cumulative q ((q:Int)-1)

theorem phase_zero : phase 0=false := rfl

theorem phase_even (q : Nat) : phase (2*q)=phase q := by
  unfold phase
  rw [show ((2*q:Nat):Int)-1=2*((q:Int)-1)+1 by omega]
  exact (double_sum q ((q:Int)-1)).2

theorem phase_odd (q : Nat) : phase (2*q+1)= !(phase q) := by
  unfold phase
  rw [show ((2*q+1:Nat):Int)-1=2*(q:Int) by omega]
  change (cumulative (2*q) (2*(q:Int)) ^^ green (2*q) (2*(q:Int)))=_
  rw [(double_sum q (q:Int)).1,(dilate q (q:Int)).1,central q]
  cases cumulative q ((q:Int)-1) <;> decide

end Rule30ThueGreen
#print axioms Rule30ThueGreen.two_ticks
#print axioms Rule30ThueGreen.dilate
#print axioms Rule30ThueGreen.odd_row
#print axioms Rule30ThueGreen.central
#print axioms Rule30ThueGreen.double_sum
#print axioms Rule30ThueGreen.phase_zero
#print axioms Rule30ThueGreen.phase_even
#print axioms Rule30ThueGreen.phase_odd
