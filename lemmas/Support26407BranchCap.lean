prelude
import Support26407FirstBatched
import Support26407FirstPhysicalCap
import Support26407BranchPure

namespace Support26407BranchCap
open Force8191Euler Repeated41TailRows Support26407FirstEdge Support26407FirstCheck
open Support26407FactorSupport Support26407PackingLedger Support26407PackingPhysical
open Support26407ChainGeometry Support26407FirstMass
open Support26407FirstBatched (edgeReject)
open Support26407SieveBox (minPrime)

/-- Certify lower bounds for the first multiplier at the listed roots. The
optional small-multiplier test is used when all unused anchors exceed 127. -/
def edges (rn rd f : Nat) (ban : List Nat) (r : Row) (pure : Bool) : Bool :=
  r.trials.all fun (q,n) => decide (2≤n) && (List.range n).all (fun k =>
    (pure && decide (k<128 ∧ k∉([2,4,8,16,32,64,82] : List Nat))) ||
    edgeReject rn rd f ban r.divisors q k)

private theorem allowed {rn rd f q k : Nat} {ban ds : List Nat} (pass : Pass rn rd f ban q k) :
    edgeReject rn rd f ban ds q k = false := by
  obtain ⟨lo,even,above,allow,prime,cross⟩ := pass
  unfold edgeReject
  simp only [Bool.or_eq_false_iff]
  exact ⟨⟨decide_eq_false (by omega),Support26407ZeroCheck.reject_prime above allow prime⟩,
    decide_eq_false (Nat.not_le_of_lt cross)⟩

/-- The actual first supplier satisfies the certified root bound, including the
small-multiplier test for a branch whose unsupplied core anchors are all large. -/
private theorem lower_best {rn rd f q k : Nat} {ban : List Nat} {r : Row} {pure : Bool}
    (valid : edges rn rd f ban r pure = true) (pass : Pass rn rd f ban q k)
    (whitelist : pure = true → k<128 → k ∈ ([2,4,8,16,32,64,82] : List Nat)) :
    lower r q ≤ k := by
  apply Nat.max_le.mpr
  refine ⟨pass.1,?_⟩
  cases lookup : r.trials.lookup q with
  | none => exact pass.1
  | some n =>
    obtain ⟨before,after,split,_⟩ := List.lookup_eq_some_iff.mp lookup
    have member : (q,n) ∈ r.trials := split ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have trial := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid (q,n) member)).2
    change n≤k
    apply Nat.le_of_not_gt
    intro early
    have yes := List.all_eq_true.mp trial k (List.mem_range.mpr early)
    rcases Bool.or_eq_true_iff.mp yes with restricted | rejected
    · obtain ⟨on,check⟩ := Bool.and_eq_true_iff.mp restricted
      obtain ⟨small,excluded⟩ := of_decide_eq_true check
      exact excluded (whitelist on small)
    · rw [allowed pass] at rejected
      contradiction

/-- The cheaper geometric or first-supplier charge bounds an entire physical
path on the enlarged branch core. -/
theorem cap (r : Row) (pure : Bool) {V K out ban : List Nat}
    (checked : edges (eulerNum K) K.prod (minPrime K) ban r pure = true)
    (laws : Laws V K out) (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    (outside : ∀ p ∈ out, minPrime K < p ∧ p ∉ ban)
    (anchors : pure = true → ∀ t ∈ unusedAnchors K, 128≤t)
    {u v : Nat} (hu : 0<u) (hv : 0<v)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) : PathBound out (rate r) := by
  intro q tail inside _ steps
  have root := inside (List.mem_cons_self ..)
  have big := (ordinary q (outside_mem laws root)).1.1
  have geometric := unrestricted big inside steps
  have below : ∀ p ∈ out, minPrime K < p := fun p hp => (outside p hp).1
  have first := Support26407FirstEdge.cap_of_bounds big (lower_ge r q) inside steps (by
    intro p hp k hk edge
    have pass := actual_pass laws ordinary below (fun w hw => (outside w hw).2) hu hv balance
      (g:=1) (by decide) (Nat.mul_one _).symm (Nat.mul_one _).symm root hp hk edge
    apply lower_best checked pass
    intro on small
    have bound : k≤minPrime K := Nat.le_trans (by omega : k≤18128) (Nat.le_max_left ..)
    exact Support26407BranchPure.whitelist laws ordinary root hp hk edge below small bound (anchors on))
  rw [rate,← Nat.mul_min_mul_right]
  exact Nat.le_min_of_le_of_le geometric first

#print axioms cap
end Support26407BranchCap
