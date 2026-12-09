prelude
import Support26407FirstCheck
import Support26407ZeroComputation
import Support26407ZeroMass

namespace Support26407FirstValues
open Force8191Euler Support26407DirectMasks Support26407PackingRows Support26407PackingMass
open Support26407PackingLedger Support26407PackingDP Support26407ChainGeometry
open Support26407SieveBox Support26407FirstCheck Support26407ZeroSorted
open Support26407ForestAnchors Repeated41TailRows

def keys (r : Row) : List Nat := r.trials.map Prod.fst

def upper (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  let A := fastAnchors K
  let f := minPrime K
  let rs := Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f (Support26407ZeroCheck.banned arm)
  1217+(rs.map (rate r)).sum+charges r.prices (2^A.length-1)

def rays (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  let A := fastAnchors K
  let f := minPrime K
  (List.range (2^A.length)).all fun s => s==0 ||
    Support26407ZeroCheck.plane f (Support26407ZeroCheck.banned arm ++ keys r) r.divisors
      (charges r.prices s) (2*(choose s A).prod) 16

def exceptions (arm : Arm) (r : Row) :=
  let A := fastAnchors (core arm r.mask)
  (keys r).all fun q => mask A q == 0 || decide (rate r q ≤ charges r.prices (mask A q))

def valid (arm : Arm) (r : Row) :=
  let K := core arm r.mask
  ((edges arm r && rays arm r) && exceptions arm r) && decide
    (eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
      (2*K.prod*(exceptionalFloor*exceptionalFloor))*(L-upper arm r))

theorem checked_edges {arm : Arm} {r : Row} (ok : valid arm r=true) : edges arm r=true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1

theorem short {arm : Arm} {r : Row} (ok : valid arm r=true) :
    let K := core arm r.mask
    eulerNum K*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
      (2*K.prod*(exceptionalFloor*exceptionalFloor))*(L-upper arm r) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2

theorem tagged {arm : Arm} {r : Row} (ok : valid arm r=true)
    (s : Nat) (nz : s≠0) (inc : s &&& (2^(unusedAnchors (core arm r.mask)).length-1)=s)
    (q a b : Nat) (label : s=mask (unusedAnchors (core arm r.mask)) q)
    (ha : 0<a) (shape : q+1=2^a*41^b*(choose s (unusedAnchors (core arm r.mask))).prod)
    (above : minPrime (core arm r.mask)<q)
    (allow : q∉Support26407ZeroCheck.banned arm) (prime : PrimeDivisors q) :
    rate r q ≤ charges r.prices s := by
  rw [agree] at inc label shape
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  by_cases member : q∈keys r
  · have price := List.all_eq_true.mp h.2 q member
    change (mask (fastAnchors (core arm r.mask)) q == 0 ||
      decide (rate r q ≤ charges r.prices (mask (fastAnchors (core arm r.mask)) q))) = true at price
    rw [←label] at price
    rcases Bool.or_eq_true_iff.mp price with zero|paid
    · exact False.elim (nz (beq_iff_eq.mp zero))
    · exact of_decide_eq_true paid
  · have outside : q∉Support26407ZeroCheck.banned arm ++ keys r := by
      intro hq
      exact (List.mem_append.mp hq).elim allow member
    have size := Nat.pow_pos (n:=(fastAnchors (core arm r.mask)).length) (by decide : 0<2)
    have le := inc ▸ (Nat.and_le_right (n:=s) (m:=2^(fastAnchors (core arm r.mask)).length-1))
    have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h.1).2 s (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp row with zero|plane
    · exact False.elim (nz (beq_iff_eq.mp zero))
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
      apply Nat.le_trans (Nat.min_le_left ..)
      apply Support26407ChainRectangle.ceil_le_of_cover (by have := prime.1; omega)
      apply Support26407ZeroCheck.plane_bound above outside prime _ (i:=i) (b:=b) _ plane
      rw [shape,Nat.pow_succ]
      ac_rfl

theorem upper_eq (arm : Arm) (r : Row) :
    let K := core arm r.mask
    upper arm r = 1217+((Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots (minPrime K)
      (Support26407ZeroCheck.banned arm)).map (rate r)).sum+charges r.prices (2^(unusedAnchors K).length-1) := by
  simp only [upper,agree]

#print axioms tagged
#print axioms short
end Support26407FirstValues
