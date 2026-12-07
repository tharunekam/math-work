import W51CodedWallComplexity

/-! Read the two surviving octal residues in the sponsor's own autonomous
integer rule. This makes the obstruction a property of the exact period-three
free stream, with no change of initial state or hidden observation. -/
namespace W51.TripleResidueComplexity

open Ruliology.CellularAutomata
open Rule30ZeroBoundary
open Rule30ZeroBoundary.IntegerForm (F iter rowOfNat testBit_F_zero testBit_F_succ zrow_rowOfNat_col1)
open Rule30ZeroWallDiagonals (factorCount)
open W51.CodedWallComplexity (triple_word_excess)

def halvedWord (y i : Nat) := decide (iter F (3*i) y%8=1)

private theorem iter_add (y t u : Nat) : iter F (t+u) y=iter F u (iter F t y) := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg F ih

private theorem first_bits {n d : Nat} (eq : n%8=d) (i : Nat) (small : i<3) :
    n.testBit i=d.testBit i := by
  have e := congrArg (fun z : Nat => z.testBit i) eq
  change (n%2^3).testBit i=d.testBit i at e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and] using e

private theorem three_bits (y : Nat) (good : y%8=1 ∨ y%8=4) :
    y.testBit 0=decide (y%8=1) ∧
    (F y).testBit 0=y.testBit 0 ∧ (F (F y)).testBit 0= !(y.testBit 0) := by
  have update : (F y).testBit 1=xor (y.testBit 2) (y.testBit 1 || y.testBit 0) :=
    testBit_F_succ y 0
  rcases good with h|h
  · have b0 : y.testBit 0=true := first_bits h 0 (by decide)
    have b1 : y.testBit 1=false := first_bits h 1 (by decide)
    have b2 : y.testBit 2=false := first_bits h 2 (by decide)
    rw [testBit_F_zero (F y),testBit_F_zero y,update,b0,b1,b2,h] <;> decide
  · have b0 : y.testBit 0=false := first_bits h 0 (by decide)
    have b1 : y.testBit 1=false := first_bits h 1 (by decide)
    have b2 : y.testBit 2=true := first_bits h 2 (by decide)
    rw [testBit_F_zero (F y),testBit_F_zero y,update,b0,b1,b2,h] <;> decide

theorem exact_triples (y i : Nat)
    (good : iter F (3*i) y%8=1 ∨ iter F (3*i) y%8=4) :
    zrow (rowOfNat y) (3*i) 1=halvedWord y i ∧
    zrow (rowOfNat y) (3*i+1) 1=zrow (rowOfNat y) (3*i) 1 ∧
    zrow (rowOfNat y) (3*i+2) 1= !(zrow (rowOfNat y) (3*i) 1) := by
  simp only [zrow_rowOfNat_col1,halvedWord,iter_add y (3*i) 1,iter_add y (3*i) 2]
  exact three_bits _ good

/-- A natural number trapped in {1,4} at all sampled times must carry a
binary octal itinerary with arbitrarily large factor-count excess. -/
theorem obstruction_excess (y : Nat)
    (trapped : ∀ i,iter F (3*i) y%8=1 ∨ iter F (3*i) y%8=4) :
    ∀ K,∃ N,∀ n,N≤n → n+K<factorCount (halvedWord y) n := by
  have positive : y≠0 := by
    intro e
    have h := trapped 0
    rw [e] at h
    exact (by decide : ¬((0:Nat)%8=1 ∨ 0%8=4)) h
  have last : rowOfNat y (y.log2+1)=true := Nat.testBit_log2 positive
  have finite (j : Nat) (beyond : y.log2+1<j) : rowOfNat y j=false := by
    cases j with
    | zero => omega
    | succ j =>
      exact Nat.testBit_lt_two_pow ((Nat.log2_lt positive).mp (by omega))
  have out := triple_word_excess (L:=rowOfNat y) (m:=y.log2+1) (by omega) last finite
    (fun i => (exact_triples y i (trapped i)).2)
  have eq : (fun i => zrow (rowOfNat y) (3*i) 1)=halvedWord y :=
    funext fun i => (exact_triples y i (trapped i)).1
  rw [eq] at out
  exact out

/-- A bounded-excess subsequence is a sufficient analytic escape test for
one finite integer trajectory. -/
theorem escape_of_bounded_excess (y K : Nat)
    (simple : ∀ N,∃ n,N≤n ∧ factorCount (halvedWord y) n≤n+K) :
    ∃ i,iter F (3*i) y%8≠1 ∧ iter F (3*i) y%8≠4 := by
  classical
  by_contra no
  have trapped (i : Nat) : iter F (3*i) y%8=1 ∨ iter F (3*i) y%8=4 := by
    by_cases h : iter F (3*i) y%8=1
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h4 => no ⟨i,h,h4⟩)
  obtain ⟨N,wide⟩ := obstruction_excess y trapped K
  obtain ⟨n,late,small⟩ := simple N
  have big := wide n late
  omega

#print axioms exact_triples
#print axioms obstruction_excess
#print axioms escape_of_bounded_excess
end W51.TripleResidueComplexity
