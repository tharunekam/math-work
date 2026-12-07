import W51TripleItinerary

/-! The white-wall digit stream records a fresh spatial distinction at every
proposed temporal period. The complete first mismatch between two streams is
read from their first unequal spatial bit. -/
namespace W51.TripleSeparation
open W51.TripleEscape (sample freeThree)
open W51.TripleItinerary (same_digits)
open W51.ForcedPacked (tick physical)

private theorem bits_iff (x y k : Nat) :
    x%2^k=y%2^k ↔ ∀ i,i<k → x.testBit i=y.testBit i := by
  constructor
  · intro e i hi
    have bit := congrArg (fun z : Nat => z.testBit i) e
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] using bit
  · intro same
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i<k
    · simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,same i hi]
    · simp only [Nat.testBit_mod_two_pow,decide_eq_false hi,Bool.false_and]

/-- The first disagreement of the sampled octal streams occurs at the
block containing the first unequal bit of the initial integer states. -/
theorem first_difference {x y d : Nat}
    (first : ∀ i,i<d → x.testBit i=y.testBit i)
    (different : x.testBit d≠y.testBit d) :
    (∀ j,j<d/3 → sample x j%8=sample y j%8) ∧
      sample x (d/3)%8≠sample y (d/3)%8 := by
  have before := (same_digits x y (d/3)).mpr ((bits_iff _ _ _).mpr
    (fun i hi => first i (by omega)))
  refine ⟨before,?_⟩
  intro same
  have extended : ∀ j,j<d/3+1 → sample x j%8=sample y j%8 := by
    intro j hj
    by_cases h : j<d/3
    · exact before j h
    · simpa only [show j=d/3 by omega] using same
  exact different ((bits_iff _ _ _).mp ((same_digits _ _ _).mp extended) d (by omega))

private def Top (x a : Nat) := x.testBit a=true ∧ ∀ j,a<j → x.testBit j=false

private theorem start (x : Nat) (positive : x≠0) : Top x x.log2 := by
  refine ⟨Nat.testBit_log2 positive,?_⟩
  intro j high
  exact Nat.testBit_lt_two_pow ((Nat.log2_lt positive).mp high)

private theorem step_top (x a : Nat) (initial : Top x a) :
    Top (tick false x) (a+1) ∧ (tick false x).testBit a=true := by
  have next (j : Nat) :
      (tick false x).testBit (j+1)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) :=
    (physical (fun _ => false) x).2 0 j
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [next,initial.2 (a+2) (by omega),initial.2 (a+1) (by omega),initial.1] <;> rfl
  · intro j high
    cases j with
    | zero => omega
    | succ j =>
      rw [next,initial.2 (j+2) (by omega),initial.2 (j+1) (by omega),
        initial.2 j (by omega)] <;> rfl
  · cases a with
    | zero =>
      have low : (tick false x).testBit 0=xor (x.testBit 1) (x.testBit 0 || false) :=
        (physical (fun _ => false) x).1 0
      rw [low,initial.2 1 (by decide),initial.1] <;> rfl
    | succ j =>
      rw [next,initial.2 (j+2) (by omega),initial.1] <;> rfl

private theorem three (x a : Nat) (initial : Top x a) :
    Top (freeThree x) (a+3) ∧ (freeThree x).testBit (a+2)=true := by
  have one := (step_top _ _ initial).1
  have two := (step_top _ _ one).1
  exact step_top _ _ two

private theorem at_time (x a : Nat) (initial : Top x a) (k : Nat) :
    Top (sample x k) (a+3*k) ∧ (0<k → (sample x k).testBit (a+3*k-1)=true) := by
  induction k with
  | zero => exact ⟨initial,by omega⟩
  | succ k ih =>
    have e := three _ _ ih.1
    change Top (freeThree (sample x k)) (a+3*(k+1)) ∧
      (0<k+1 → (freeThree (sample x k)).testBit (a+3*(k+1)-1)=true)
    rw [show a+3*(k+1)-1=a+3*k+2 by omega,show a+3*(k+1)=a+3*k+3 by omega]
    exact ⟨e.1,fun _ => e.2⟩

theorem sample_add (x t j : Nat) : sample (sample x t) j=sample x (t+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg freeThree ih

/-- Number of successive three-tick blocks sufficient to distinguish times
t and t+p. x.log2 is the index of the initial highest set bit. -/
def window (x t p : Nat) := (x.log2+2)/3+t+p

theorem shift_defect (x t p : Nat) (positive : x≠0) (period : 0<p) :
    ∃ j,j<window x t p ∧ sample x (t+j)%8≠sample x (t+j+p)%8 := by
  classical
  let a := x.log2
  let d := a+3*(t+p)-1
  have old := (at_time x a (start x positive) t).1.2 d (by dsimp [d]; omega)
  have new := (at_time x a (start x positive) (t+p)).2 (by omega)
  change (sample x (t+p)).testBit d=true at new
  by_contra absent
  have same (j : Nat) (early : j<window x t p) :
      sample (sample x t) j%8=sample (sample x (t+p)) j%8 := by
    rw [sample_add,sample_add,show t+p+j=t+j+p by omega]
    exact Classical.byContradiction (fun bad => absent ⟨j,early,bad⟩)
  have congruent := (same_digits _ _ _).mp same
  have seen := (bits_iff _ _ _).mp congruent d (by dsimp [d,a,window]; omega)
  rw [old,new] at seen
  contradiction

/-- In particular the autonomous residue itinerary of every nonzero finite
row is aperiodic after every possible starting time. -/
theorem nonperiodic {x : Nat} (positive : x≠0) :
    ¬∃ t p : Nat,0<p ∧ ∀ j,sample x (t+j)%8=sample x (t+j+p)%8 := by
  rintro ⟨t,p,hp,clock⟩
  obtain ⟨j,_,bad⟩ := shift_defect x t p positive hp
  exact bad (clock j)

#print axioms first_difference
#print axioms sample_add
#print axioms shift_defect
#print axioms nonperiodic
end W51.TripleSeparation
