prelude
import Support26407FirstEdge
import Support26407ZeroCheck

namespace Support26407FirstCheck
open Force8191Euler Support26407DirectMasks Support26407PackingRows
open Support26407PackingMass Support26407ChainGeometry Support26407FirstEdge
open Support26407ZeroCheck (reject reject_prime banned)

/-- A trial (q,n) certifies that a first supplier of the root q needs multiplier at least n. -/
structure Row extends Support26407ZeroCheck.Row where
  trials : List (Nat × Nat)
  deriving Repr

def lower (r : Row) (q : Nat) : Nat := max 2 ((r.trials.lookup q).getD 2)

theorem lower_ge (r : Row) (q : Nat) : 2 ≤ lower r q := Nat.le_max_left ..

def rate (r : Row) (q : Nat) : Nat :=
  min (ceilUnits (2*L) (q-1)) (ceilUnits L (q-1) + ceilUnits (2*L) (lower r q*q-2))

private def skip (rn rd f : Nat) (forbid ds : List Nat) (q k : Nat) : Bool :=
  let p := k*q-1
  decide (k<2 ∨ k%2≠0) || reject f forbid ds (p+1) ||
    decide (2*(rd*q)*p ≤ (p+1)*(rn*(q+1)))

def edges (arm : Arm) (r : Row) : Bool :=
  let K := core arm r.mask
  let f := Support26407SieveBox.minPrime K
  let rn := eulerNum K
  let rd := K.prod
  r.trials.all fun (q,n) =>
    decide (2≤n) && (List.range n).all (skip rn rd f (banned arm) r.divisors q)

private theorem cannot_skip {rn rd f q k : Nat} {forbid ds : List Nat}
    (pass : Pass rn rd f forbid q k) : skip rn rd f forbid ds q k = false := by
  obtain ⟨lo,even,above,allow,prime,cross⟩ := pass
  unfold skip
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨decide_eq_false (by omega),reject_prime above allow prime⟩,
    decide_eq_false (Nat.not_le_of_lt cross)⟩

/-- Every multiplier passing the physical tests is at least the checked bound of its root. -/
theorem lower_ok {arm : Arm} {r : Row} (valid : edges arm r = true) {q k : Nat}
    (pass : Pass (eulerNum (core arm r.mask)) (core arm r.mask).prod
      (Support26407SieveBox.minPrime (core arm r.mask)) (banned arm) q k) :
    lower r q ≤ k := by
  have two : 2≤k := pass.1
  unfold lower
  apply Nat.max_le.mpr
  refine ⟨two,?_⟩
  cases lookup : r.trials.lookup q with
  | none => exact two
  | some n =>
    obtain ⟨before,after,split,_⟩ := List.lookup_eq_some_iff.mp lookup
    have member : (q,n) ∈ r.trials := split ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have trial := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid (q,n) member)).2
    change n≤k
    apply Nat.le_of_not_gt
    intro wrong
    have hk := List.all_eq_true.mp trial k (List.mem_range.mpr (by omega))
    rw [cannot_skip pass] at hk
    contradiction

#print axioms lower_ok
end Support26407FirstCheck
