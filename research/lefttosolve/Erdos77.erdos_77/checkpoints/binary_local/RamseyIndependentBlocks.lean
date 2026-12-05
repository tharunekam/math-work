prelude
import RamseyTwoClosures

namespace Erdos77Blocks

open Erdos77Binary (Cube)
open Erdos77Harris (population)
open Erdos77ExtensionRows (Mask wordRow)

/-- An event depends only on coordinates in the indicated part. -/
def On (n : Nat) (a : Mask) (c : Bool) (P : Cube n → Bool) : Prop :=
  ∀ x y,(∀i,i<n → a i=c → wordRow n x i=wordRow n y i) → P x=P y

private theorem on_tail (n : Nat) (a : Mask) (c z : Bool) (P : Cube (n+1) → Bool) (h : On (n+1) a c P) :
    On n a c (fun x => P (z,x)) := by
  intro x y eq
  apply h
  intro i hi ai
  by_cases e : i=n
  · simp [wordRow,e]
  · simpa only [wordRow,if_neg e] using eq i (by omega) ai

private theorem other_bit (n : Nat) (a : Mask) (c : Bool) (P : Cube (n+1) → Bool)
    (h : On (n+1) a c P) (off : a n≠c) :
    (fun x => P (false,x))=(fun x => P (true,x)) := by
  funext x
  apply h
  intro i hi ai
  have ne : i≠n := fun e => off (e ▸ ai)
  simp only [wordRow,if_neg ne]

/-- Events defined on complementary vertex blocks are exactly independent
under uniform random choices of the neighborhood word. -/
theorem independent_blocks (n : Nat) (a : Mask) (P Q : Cube n → Bool) (hp : On n a true P) (hq : On n a false Q) :
    (2:Int)^n*population n (fun x => P x && Q x)=population n P*population n Q := by
  induction n with
  | zero =>
    change 1*Erdos77CycleGap.bit (P () && Q ())=Erdos77CycleGap.bit (P ())*Erdos77CycleGap.bit (Q ())
    cases P () <;> cases Q () <;> decide
  | succ n ih =>
    let p (z : Bool) (x : Cube n):=P (z,x)
    let q (z : Bool) (x : Cube n):=Q (z,x)
    let j (z : Bool) (x : Cube n):=p z x && q z x
    have lo : (2:Int)^n*population n (j false)=population n (p false)*population n (q false) :=
      ih _ _ (on_tail n a true false P hp) (on_tail n a false false Q hq)
    have hi : (2:Int)^n*population n (j true)=population n (p true)*population n (q true) :=
      ih _ _ (on_tail n a true true P hp) (on_tail n a false true Q hq)
    change (2:Int)^(n+1)*(population n (j false)+population n (j true))=
      (population n (p false)+population n (p true))*(population n (q false)+population n (q true))
    rw [Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc,Int.mul_add,lo,hi]
    cases an : a n with
    | false =>
      have same : p false=p true := other_bit n a true P hp (by simp [an])
      rw [same]
      simp only [Int.mul_add,Int.add_mul]
      omega
    | true =>
      have same : q false=q true := other_bit n a false Q hq (by simp [an])
      rw [same]
      simp only [Int.mul_add,Int.add_mul]
      omega

end Erdos77Blocks

#print axioms Erdos77Blocks.independent_blocks
