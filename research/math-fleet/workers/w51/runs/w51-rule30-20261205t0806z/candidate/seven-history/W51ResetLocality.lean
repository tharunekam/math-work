import W51SevenHistory

/-! A finite input prefix determines each bit inside its eastern
causal cone when the two rows have the same prescribed driver. -/

namespace W51.ResetLocality
open W51.SevenHistory

private theorem first (x : Nat) (b : Bool) : (2*x+b.toNat).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [Bool.toNat,Nat.add_mod]

private theorem later (x : Nat) (b : Bool) (j : Nat) :
    (2*x+b.toNat).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have div : (2*x+b.toNat)/2=x := by
    cases b with
    | false => change (2*x+0)/2=x; omega
    | true => change (2*x+1)/2=x; omega
  rw [div]

theorem bit (driver a b width time j : Nat)
    (same : ∀ i, i<width → a.testBit i=b.testBit i) (inside : j+time<width) :
    (east driver a time).testBit j=(east driver b time).testBit j := by
  induction time generalizing j with
  | zero => exact same j (by omega)
  | succ time ih =>
    let x := east driver a time
    let y := east driver b time
    let feed := (driver.testBit time).toNat
    change ((2*x+feed) ^^^ (x ||| (x >>> 1))).testBit j=
      ((2*y+feed) ^^^ (y ||| (y >>> 1))).testBit j
    have center : x.testBit j=y.testBit j := ih j (by omega)
    have right : x.testBit (1+j)=y.testBit (1+j) := ih (1+j) (by omega)
    have west : (2*x+feed).testBit j=(2*y+feed).testBit j := by
      cases j with
      | zero => exact (first x _).trans (first y _).symm
      | succ j => exact (later x _ j).trans ((ih j (by omega)).trans (later y _ j).symm)
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,west,center,right]

def extend (p k : Nat) (b : Bool) : Nat := 2^k*b.toNat+p

theorem extend_bound (p k : Nat) (b : Bool) (inside : p<2^k) :
    extend p k b<2^(k+1) := by
  rw [Nat.pow_succ]
  cases b with
  | false => change 2^k*0+p<2^k*2; omega
  | true => change 2^k*1+p<2^k*2; omega

theorem extend_bits (word p k : Nat) (inside : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) :
    ∀ i, i<k+1 → word.testBit i=(extend p k (word.testBit k)).testBit i := by
  intro i hi
  unfold extend
  rw [Nat.testBit_two_pow_mul_add _ inside i]
  by_cases before : i<k
  · rw [if_pos before]
    exact same i before
  · have eq : i=k := by omega
    subst i
    rw [if_neg before,Nat.sub_self]
    cases word.testBit k <;> rfl

theorem after_bit (word p k d : Nat) (inside : p<2^k)
    (same : ∀ i, i<k → word.testBit i=p.testBit i) (ready : d+2≤k) :
    ((east 511 word d) >>> 2).testBit (k-d-2)=
      ((east 511 (extend p k (word.testBit k)) d) >>> 2).testBit (k-d-2) := by
  rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  exact bit 511 word (extend p k (word.testBit k)) (k+1) d _ (extend_bits word p k inside same) (by omega)

#print axioms bit
#print axioms extend
#print axioms extend_bound
#print axioms extend_bits
#print axioms after_bit
end W51.ResetLocality
