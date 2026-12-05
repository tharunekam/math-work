import Rows59

/-! A one-sided bitset reflection for quotient rows. A bit records a
possible total encoded as 256 times the degree plus the moment. -/
namespace Ramsey552.Packed59
open Rows59

def enc (d m : Nat) := 256*d+m

def pack (a b : Nat) (self : Bool) (bits : Nat) : Nat → Nat
  | 0 => bits
  | x+1 => let old := pack a b self bits x
           if allowed a b self (x+1) then old ||| (bits <<< enc (x+1) ((x+1)*(a*(x+1)/b))) else old

private theorem old_bit (a b : Nat) (self : Bool) (bits j x : Nat)
    (on : (pack a b self bits x).testBit j=true) :
    (pack a b self bits (x+1)).testBit j=true := by
  rw [pack];split
  · rw [Nat.testBit_or,on];rfl
  · exact on

private theorem choice {a b x : Nat} {self : Bool} (bits j r : Nat) (xr : x≤r)
    (ok : allowed a b self x=true) (base : bits.testBit j=true) :
    (pack a b self bits r).testBit (enc x (x*(a*x/b))+j)=true := by
  induction r with
  | zero =>
    have z :x=0 := by omega
    subst x;simpa [pack,enc] using base
  | succ r ih =>
    by_cases e:x=r+1
    · subst x
      rw [pack,if_pos ok,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp [base]
    · exact old_bit _ _ _ _ _ _ (ih (by omega))

def packed (a : Nat) : List (Nat×Bool) → Nat
  | [] => 1
  | (b,s)::rest => pack a b s (packed a rest) 8

theorem sound {a d m : Nat} {cols : List (Nat×Bool)} (h : RowChoice a cols d m) (small : d≤8) :
    (packed a cols).testBit (enc d m)=true := by
  induction h with
  | nil => rw [packed];change (1:Nat).testBit 0=true;decide
  | @cons b s cols x d m ok rest ih =>
    have val := choice (packed a cols) (enc d m) 8 (by omega : x≤8) ok (ih (by omega))
    change (pack a b s (packed a cols) 8).testBit (enc (x+d) (x*(a*x/b)+m))=true
    have e : enc (x+d) (x*(a*x/b)+m)=enc x (x*(a*x/b))+enc d m := by unfold enc;omega
    rw [e];exact val

def bad (xs : List Nat) (i : Nat) : Bool :=
  let a := xs[i]?.getD 0
  !(packed a (mark xs i)).testBit (enc 8 (a+5))

theorem reject (xs : List Nat) (i : Nat) (bound : i<xs.length) (failed : bad xs i=true) :
    rows xs=false := by
  cases e : rows xs with
  | false => rfl
  | true =>
    have member : (xs[i],i)∈xs.zipIdx := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i,by simpa using bound,?_⟩
      simp
    have yes := List.all_eq_true.mp e (xs[i],i) member
    change row xs[i] (mark xs i) 8 (xs[i]+5)=true at yes
    have val := sound ((row_exact _ _ _ _).mp yes) (by decide)
    unfold bad at failed
    simp [List.getElem?_eq_getElem bound,val] at failed

#print axioms sound
#print axioms reject
end Ramsey552.Packed59
