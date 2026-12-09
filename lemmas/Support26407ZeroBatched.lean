prelude
import Support26407ZeroComputation

namespace Support26407ZeroBatched
open Support26407DirectMasks Support26407PackingRows Support26407ZeroSorted
open Support26407ZeroCheck Support26407ZeroValues Support26407ChainGeometry
open Support26407PackingMass Support26407PackingDP Force8191Euler

def cell (f : Nat) (xs A : List Nat) (r : Row) (s : Nat) : Bool :=
  s==0 || plane f xs r.divisors (charges r.prices s) (2*(choose s A).prod) 16

def segment (g : Nat → Bool) (start length : Nat) :=
  (List.range' start length).all g

theorem join {g : Nat → Bool} {start n m : Nat}
    (left : segment g start n = true) (right : segment g (start+n) m = true) :
    segment g start (n+m) = true := by
  apply List.all_eq_true.mpr
  intro s hs
  have bounds := List.mem_range'_1.mp hs
  by_cases h : s < start+n
  · exact List.all_eq_true.mp left s (List.mem_range'_1.mpr (by omega))
  · exact List.all_eq_true.mp right s (List.mem_range'_1.mpr (by omega))

def margin (arm : Arm) (r : Row) (f : Nat) (xs A : List Nat) : Bool :=
  let K := core arm r.mask
  let rs := Support26407ZeroFree.freeRoots.filter fun q => decide (f<q ∧ q∉xs)
  let U := 1217+(rs.map (fun q => ceilUnits (2*L) (q-1))).sum+charges r.prices (2^A.length-1)
  decide (eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
    (2*K.prod*(exceptionalFloor*exceptionalFloor))*(L-U))

theorem valid_of (arm : Arm) (r : Row) (f : Nat) (xs A : List Nat)
    (floorEq : Support26407SieveBox.minPrime (core arm r.mask) = f)
    (bannedEq : banned arm = xs) (anchorsEq : fastAnchors (core arm r.mask) = A)
    (tags : segment (cell f xs A r) 0 (2^A.length) = true) (enough : margin arm r f xs A = true) :
    valid arm r = true := by
  rw [Support26407ZeroComputation.valid_eq]
  subst f
  subst xs
  subst A
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,enough⟩
  intro s hs
  have h := List.mem_range.mp hs
  exact List.all_eq_true.mp tags s (List.mem_range'_1.mpr (by omega))

#print axioms valid_of
end Support26407ZeroBatched
