prelude
import FirstDifference
import PhaseCoordinates

namespace Rule30UniformRays

open Rule30DyadicAnd (Orbit Seed Law)
open Rule30FirstDifference (cell all_lags)

noncomputable def ray (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) : Nat :=
  Classical.choose (all_lags x seed law (2^r) (Nat.two_pow_pos r))

theorem spec (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    0<ray x seed law r ∧ ray x seed law r≤2*2^r ∧
      (∀t,cell x (ray x seed law r) (t+2^r)= !cell x (ray x seed law r) t) ∧
      ∀i,i<ray x seed law r → ∀t,cell x i (t+2^r)=cell x i t :=
  Classical.choose_spec (all_lags x seed law (2^r) (Nat.two_pow_pos r))

theorem anti (x : Orbit) (seed : Seed x) (law : Law x) (r t : Nat) :
    cell x (ray x seed law r) (t+2^r)= !cell x (ray x seed law r) t :=
  (spec x seed law r).2.2.1 t

theorem increasing (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    ray x seed law r < ray x seed law (r+1) := by
  let i:=ray x seed law r
  let j:=ray x seed law (r+1)
  apply Classical.byContradiction; intro failure
  have small : j≤i:=by dsimp [i,j]; omega
  have twice (t : Nat) : t+2^(r+1)=t+2^r+2^r := by rw [Nat.pow_succ]; omega
  have per (t : Nat) : cell x j (t+2^(r+1))=cell x j t := by
    rw [twice]
    by_cases same:j=i
    · rw [same]
      exact (anti x seed law r (t+2^r)).trans
        ((congrArg Bool.not (anti x seed law r t)).trans (Bool.not_not _))
    · have low: j<ray x seed law r:=by change j<i; omega
      rw [(spec x seed law r).2.2.2 j low,(spec x seed law r).2.2.2 j low]
  have z:=per 0
  have a:=anti x seed law (r+1) 0
  change cell x j (0+2^(r+1))= !cell x j 0 at a
  rw [z] at a
  have no (b : Bool) : b ≠ !b := by cases b <;> decide
  exact no _ a

theorem radius (x : Orbit) (seed : Seed x) (law : Law x) (r : Nat) :
    r+1≤ray x seed law r ∧ ray x seed law r≤2^(r+1) := by
  constructor
  · induction r with
    | zero => exact (spec x seed law 0).1
    | succ r ih => have inc:=increasing x seed law r; omega
  · rw [Nat.pow_succ,Nat.mul_comm]
    exact (spec x seed law r).2.1

/-- On any complete length-2^r time interval, the r selected actual physical diagonals
realize every binary pattern exactly once. The sequence of selected offsets is fixed. -/
theorem independent_block (x : Orbit) (seed : Seed x) (law : Law x)
    (origin r : Nat) (pattern : Nat → Bool) :
    Rule30PhaseCoordinates.unique (fun t=>t<2^r ∧ ∀i,i<r → cell x (ray x seed law i) (origin+t)=pattern i) :=
  Rule30PhaseCoordinates.unique_phase _ (anti x seed law) origin pattern r

end Rule30UniformRays
#print axioms Rule30UniformRays.anti
#print axioms Rule30UniformRays.increasing
#print axioms Rule30UniformRays.radius
#print axioms Rule30UniformRays.independent_block
