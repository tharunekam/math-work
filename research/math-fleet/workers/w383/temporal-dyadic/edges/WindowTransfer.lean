prelude
import FullWindow

namespace Rule30WindowTransfer

open Rule30PairFlux (total)
open Rule30WindowDefect (impulse)
open Rule30Flux16 (mask)
open Rule30SeedFlux (bit)
open Rule30FullWindow (pairs width)

/-- The endpoint measurement at a single age, restricted to its complete nonwhite support. -/
def rowValue (T h t : Nat) :=
  total (fun j => mask (h+j) (impulse (bit 1 T j)) t) (2*T+1)

private theorem zero_mask (a t : Nat) : mask a (impulse false) t=false := by
  rw [Rule30ImpulseRank.impulse_image]
  have e : Rule30ImpulseRank.image 0=0 := by decide +kernel
  simp [Rule30ImpulseRank.charge,e]

private theorem split_impulse (a t : Nat) (b c : Bool) :
    mask a (impulse (b ^^ c)) t = (mask a (impulse b) t ^^ mask a (impulse c) t) := by
  cases b <;> cases c <;> simp [zero_mask]

private theorem rearrange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem sum_split (f g : Nat → Bool) (n : Nat) :
    total (fun j=>f j ^^ g j) n=(total f n ^^ total g n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; exact rearrange _ _ _ _

private theorem zero_pad (f : Nat → Bool) (n k : Nat) (zero : ∀ j, n≤j → f j=false) :
    total f (n+k)=total f n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,total,ih,zero _ (by omega),Bool.xor_false]

private theorem cut (T h t w : Nat) (hw : 2*T+1≤w) :
    total (fun j => mask (h+j) (impulse (bit 1 T j)) t) w=rowValue T h t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hw
  apply zero_pad
  intro j hj
  rw [Rule30FullWindow.right_blank T (j:Int) (by omega),zero_mask]

/-- An arbitrary true age window computes the bitwise difference of two endpoint measurements. -/
theorem endpoint (T h t : Nat) : pairs T h t=(rowValue T h t ^^ rowValue (T+16) h t) := by
  rw [Rule30FullWindow.whole,←Rule30ImpulseRank.all_impulses]
  let w := width T
  change total _ w=_
  have atSite (j : Nat) : Rule30FullWindow.changes T j=(bit 1 T (j:Int) ^^ bit 1 (T+16) (j:Int)) := by
    simp only [Rule30FullWindow.changes,Rule30FullWindow.sample,Nat.add_zero,
      show ((j+2:Nat):Int)-2=(j:Int) by omega]
  have q := Rule30PairFlux.total_congr_before
    (fun j=>mask (h+j) (impulse (Rule30FullWindow.changes T j)) t)
    (fun j=>mask (h+j) (impulse (bit 1 T j)) t ^^ mask (h+j) (impulse (bit 1 (T+16) j)) t)
    w (fun j _=>by rw [atSite,split_impulse])
  have sz : 2*(T+16)+1≤w := by dsimp [w,width]; omega
  rw [q,sum_split,cut T h t w (by omega),cut (T+16) h t w sz]

/-- All intermediate 16-row blocks cancel exactly. Both endpoints may be arbitrarily late. -/
theorem consecutive (T h t k : Nat) :
    total (fun i => pairs (T+16*i) h t) k=(rowValue T h t ^^ rowValue (T+16*k) h t) := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,ih,endpoint,Bool.xor_assoc,←Bool.xor_assoc (rowValue (T+16*k) h t),
      Bool.xor_self,Bool.false_xor]
    rw [show T+16*(k+1)=T+16*k+16 by omega]

end Rule30WindowTransfer
#print axioms Rule30WindowTransfer.endpoint
#print axioms Rule30WindowTransfer.consecutive
