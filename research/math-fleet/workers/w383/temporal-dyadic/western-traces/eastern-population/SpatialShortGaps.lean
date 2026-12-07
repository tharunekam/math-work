prelude
import EasternGap8Transfer
import EasternGap9Transfer
import EasternGapMeaning

namespace Rule30SpatialGaps
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30WindowSum (total)
open Rule30GapBudget (shortPairs)

def blacks (x : Orbit) (a n : Nat) (z : Int) : Nat := total (fun i=>bit (x (a+i) z)) n

def pairs (x : Orbit) (g a n : Nat) (z : Int) : Nat := shortPairs g (fun i=>x (a+i) z) n

def box (f : Int → Nat) (w : Int) (L : Nat) : Nat := total (fun j=>f (w+(j:Int))) L

private theorem count_le (x : Orbit) (a n : Nat) (z : Int) : blacks x a n z ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    change blacks x a n z+bit (x (a+n) z)≤n+1
    cases h : x (a+n) z <;> simp [bit] <;> omega

private theorem boundary (f : Nat → Nat) (L : Nat) :
    total (fun i=>f (i+2)) L + f 0 + f 1 = total f L + f L + f (L+1) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [total,show L+1+1=L+2 by omega]
    omega

private theorem sum_local (f e : Nat → Nat) (price L : Nat)
    (local_ : ∀ i, 2*f i≤f (i+2)+price*e i+5) :
    2*total f L ≤ total (fun i=>f (i+2)) L+price*total e L+5*L := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    have step:=local_ L
    simp only [total,Nat.mul_add,Nat.mul_succ]
    omega

theorem rectangle (x : Orbit) (law : Law x) (a n L : Nat) (w : Int) :
    box (blacks x a n) w L ≤ 3*box (pairs x 8 a n) w L+5*L+2*n ∧
    box (blacks x a n) w L ≤ 4*box (pairs x 7 a n) w L+5*L+2*n := by
  let f := fun j : Nat=>blacks x a n (w+(j:Int))
  let e := fun g j : Nat=>pairs x g a n (w+(j:Int))
  have three (i : Nat) : 2*f i≤f (i+2)+3*e 8 i+5 := by
    have h:=Rule30Gap9.gap_bound x law a n (w+(i:Int))
    change 2*blacks x a n (w+(i:Int))≤blacks x a n (w+(i:Int)+2)+3*pairs x 8 a n (w+(i:Int))+5 at h
    simpa only [f,e,show w+((i+2:Nat):Int)=w+(i:Int)+2 by omega] using h
  have four (i : Nat) : 2*f i≤f (i+2)+4*e 7 i+5 := by
    have h:=Rule30Gap8.gap_bound x law a n (w+(i:Int))
    change 2*blacks x a n (w+(i:Int))≤blacks x a n (w+(i:Int)+2)+4*pairs x 7 a n (w+(i:Int))+5 at h
    simpa only [f,e,show w+((i+2:Nat):Int)=w+(i:Int)+2 by omega] using h
  have left:=sum_local f (e 8) 3 L three
  have right:=sum_local f (e 7) 4 L four
  have shift:=boundary f L
  have end1 : f L≤n := count_le x a n _
  have end2 : f (L+1)≤n := count_le x a n _
  change total f L≤3*total (e 8) L+5*L+2*n ∧ total f L≤4*total (e 7) L+5*L+2*n
  omega

end Rule30SpatialGaps
#print axioms Rule30SpatialGaps.rectangle
