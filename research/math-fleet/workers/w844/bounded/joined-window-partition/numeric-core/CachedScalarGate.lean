module
public import ScalarRows
public import CachedBlocks

@[expose] public section
namespace W844MiddleSlice4_1.ScalarRows
open ScalarBlockChain W844Large4

noncomputable def cachedScore (S A : Nat) (st : Boundary) (primes : List Nat) : Int :=
  if st.stopped then 0 else
    (CachedBlocks.block 30110134441897 31110 A S PLm NLm primes st.rough st.mask).total

theorem cachedScore_eq (S A : Nat) (st : Boundary) (primes : List Nat) :
    cachedScore S A st primes = score 30110134441897 31110 A S PLm NLm st primes := by
  simp only [cachedScore, score, CachedBlocks.block_eq]

noncomputable abbrev CachedGate (S A i : Nat) (v : Int) : Prop :=
  cachedScore S A (entry S A i) (groups[i]!) = v

theorem fromCached {S A i : Nat} {v : Int} (h : CachedGate S A i v) : Gate S A i v :=
  (cachedScore_eq S A (entry S A i) (groups[i]!)).symm.trans h

end W844MiddleSlice4_1.ScalarRows
#print axioms W844MiddleSlice4_1.ScalarRows.fromCached
