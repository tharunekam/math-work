module
prelude
public import FrontierSparseBits
public import FrontierCachedSearch
public import FrontierDecision

@[expose] public section
namespace Erdos41.FrontierSparseCached
open FrontierSearch

/-- Test the same fixed grid with a sparse-bit traversal of each set of
admissible next entries. The fallback for a value above the ceiling is
identical to that in the original cached search. -/
def empty (ceiling : Nat) (d : Nat → Nat) :
    Nat → Nat → List Nat → FrontierCachedGrid.Grid → Bool
  | 0,_,_,_ => false
  | k+1,depth,row,s =>
    let cap := d (depth+1)
    let two := s.a31 >>> ceiling
    let one := s.a32 >>> (2*ceiling)
    let options := available (fun _ => one) cap row
    FrontierSparseBits.all (fun x => two.testBit (2*x) ||
      if x≤ceiling then empty ceiling d k (depth+1) (x::row) (FrontierCachedGrid.step s x (ceiling-x))
      else FrontierCandidates.empty d k (depth+1) (x::row)) (cap+1) options

theorem sound (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (row : List Nat) (s : FrontierCachedGrid.Grid)
    (yes : empty ceiling d k depth row s=true) :
    FrontierCachedSearch.empty ceiling d k depth row s=true := by
  induction k generalizing depth row s with
  | zero => exact yes
  | succ k ih =>
    let cap := d (depth+1)
    let one := s.a32 >>> (2*ceiling)
    let two := s.a31 >>> ceiling
    let options := available (fun _ => one) cap row
    let test := fun x => two.testBit (2*x) ||
      if x≤ceiling then empty ceiling d k (depth+1) (x::row) (FrontierCachedGrid.step s x (ceiling-x))
      else FrontierCandidates.empty d k (depth+1) (x::row)
    change FrontierSparseBits.all test (cap+1) options=true at yes
    rw [FrontierCachedSearch.empty]
    apply FrontierDecision.all_bits
    · let a := 2^(cap+1)-1
      have pos_ := Nat.two_pow_pos (cap+1)
      have lim : a<2^(cap+1) := by dsimp [a]; omega
      have cb := Nat.lt_log2_self (n:=cap)
      change available (fun _ => one) cap row<2^(2^(cap.log2+1))
      apply Nat.lt_of_lt_of_le (Nat.xor_lt_two_pow lim (Nat.lt_of_le_of_lt Nat.and_le_left lim))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · intro i _ mark
      change options.testBit i=true at mark
      have paid := FrontierSparseBits.at_bit test (cap+1) options i yes mark
      change (two.testBit (2*(0+i)) || _) = true
      dsimp only [test] at paid
      rw [Nat.zero_add]
      cases coll : two.testBit (2*i) with
      | true => simp
      | false =>
        rw [coll,Bool.false_or] at paid
        simp only [Bool.false_or]
        by_cases ic : i≤ceiling
        · rw [if_pos ic] at paid ⊢; exact ih _ _ _ paid
        · rwa [if_neg ic] at paid ⊢

def run (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (row : List Nat) :=
  empty ceiling d k depth row (FrontierCachedGrid.build ceiling row)

theorem certificate (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (row : List Nat)
    (passed : run ceiling d k depth row=true) : FrontierCachedSearch.run ceiling d k depth row=true :=
  sound _ _ _ _ _ _ passed

end Erdos41.FrontierSparseCached
#print axioms Erdos41.FrontierSparseCached.sound
#print axioms Erdos41.FrontierSparseCached.certificate
