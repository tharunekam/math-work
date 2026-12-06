import W51ForcedRunJump

/-! Invert a complete normalized black run to any specified finite
precision. This yields the unique high input residue for an arbitrary
desired output prefix. -/
namespace W51.ForcedRunInverse

open W51.ForcedRunJump W51.ForcedHalf W51.ForcedPacked

def decode (d y : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let q := decode d y k
    if (burst d q).testBit k=y.testBit k then q else 2^k+q

private theorem toggle (q k : Nat) (small : q<2^k) :
    First (fun i => q.testBit i) (fun i => (2^k+q).testBit i) k := by
  have bit (j : Nat) := Nat.testBit_two_pow_mul_add 1 small j
  simp only [Nat.mul_one] at bit
  constructor
  · intro j inside
    rw [bit,if_pos inside]
  · rw [bit,if_neg (Nat.lt_irrefl k),Nat.sub_self,Nat.testBit_lt_two_pow small]
    decide

private theorem decode_spec (d y : Nat) (k : Nat) :
    decode d y k<2^k ∧ ∀ i, i<k → (burst d (decode d y k)).testBit i=y.testBit i := by
  induction k with
  | zero => exact ⟨by change 0<1; decide,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    let q := decode d y k
    have small : q<2^k := ih.1
    by_cases same : (burst d q).testBit k=y.testBit k
    · have eq : decode d y (k+1)=q := if_pos same
      rw [eq]
      refine ⟨by rw [Nat.pow_succ]; omega,?_⟩
      intro i bound
      by_cases before : i<k
      · exact ih.2 i before
      · rwa [show i=k by omega]
    · have eq : decode d y (k+1)=2^k+q := if_neg same
      rw [eq]
      refine ⟨by rw [Nat.pow_succ]; omega,?_⟩
      have first := first_burst d q (2^k+q) k (toggle q k small)
      intro i bound
      by_cases before : i<k
      · exact (first.1 i before).symm.trans (ih.2 i before)
      · rw [show i=k by omega]
        have ne := first.2
        cases a : (burst d q).testBit k <;> cases b : (burst d (2^k+q)).testBit k <;>
          cases c : y.testBit k <;> simp_all

theorem same_mod (a b k : Nat) :
    a%2^k=b%2^k ↔ ∀ i, i<k → a.testBit i=b.testBit i := by
  constructor
  · intro eq i inside
    have atBit := congrArg (fun n : Nat => n.testBit i) eq
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true inside,Bool.true_and] using atBit
  · intro same
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
    by_cases inside : i<k
    · rw [same i inside]
    · simp only [decide_eq_false inside,Bool.false_and]

theorem residue_iff (d x y k : Nat) :
    burst d x%2^k=burst d y%2^k ↔ x%2^k=y%2^k := by
  rw [same_mod,same_mod]
  constructor
  · intro given i small
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,le,first⟩ := first_of_mismatch (fun t => x.testBit t) (fun t => y.testBit t) i ne
    exact (first_burst d x y j first).2 (given j (by omega))
  · intro given i small
    by_cases eq : x=y
    · rw [eq]
    · have mismatch : ∃ t, x.testBit t≠y.testBit t := by
        apply Classical.byContradiction
        intro none
        exact eq (Nat.eq_of_testBit_eq (fun t => Classical.byContradiction (fun h => none ⟨t,h⟩)))
      obtain ⟨t,diff⟩ := mismatch
      obtain ⟨j,_,first⟩ := first_of_mismatch (fun z => x.testBit z) (fun z => y.testBit z) t diff
      have later : i<j := by
        by_cases low : j<k
        · exact False.elim (first.2 (given j low))
        · omega
      exact (first_burst d x y j first).1 i later

/-- One finite seed in the canonical starting class produces every
specified output prefix; among q<2^k it is the only one. -/
theorem unique_input (d y k : Nat) : ∃ q : Nat,
    (q<2^k ∧ rows (fun _ => true) (lift d q) (d+1)%2^k=y%2^k) ∧
      ∀ a, (a<2^k ∧ rows (fun _ => true) (lift d a) (d+1)%2^k=y%2^k) → a=q := by
  let q := decode d y k
  have spec := decode_spec d y k
  have out : burst d q%2^k=y%2^k := (same_mod _ _ _).mpr spec.2
  refine ⟨q,⟨spec.1,by rw [run_state]; exact out⟩,?_⟩
  intro a ha
  have ha' := ha.2
  rw [run_state] at ha'
  have eq := (residue_iff d a q k).mp (ha'.trans out.symm)
  rwa [Nat.mod_eq_of_lt ha.1,Nat.mod_eq_of_lt spec.1] at eq

#print axioms same_mod
#print axioms residue_iff
#print axioms unique_input
end W51.ForcedRunInverse
