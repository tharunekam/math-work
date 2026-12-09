prelude
import Support26407BranchValues
import Support26407BranchPartition

namespace Support26407PredecessorPhysical
open Force8191Euler Repeated41TailRows Support26407PackingMass Support26407FactorSupport
open Support26407PackingPhysical Support26407SieveBox Support26407SieveFloor

/-- An arbitrary finite collection of known primes can serve as the core.
All other stated absences occur explicitly in the complement test. -/
theorem contradict {V K absent : List Nat} {r : Support26407FirstCheck.Row} {pure : Bool}
    (checked : Support26407BranchValues.Checked K (K++absent) r pure)
    {u v seed : Nat} (nd : V.Nodup) (kn : K.Nodup) (known : K ⊆ V)
    (missing : ∀ t∈absent,t∉V) (hu : exceptionalFloor≤u) (hv : exceptionalFloor≤v)
    (ordinary : ∀ t∈V, PrimeDivisors t ∧ t≠2 ∧ t≠41)
    (child : ∀ p∈V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t∈V, ∀ p∈V, ∀ w∈V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t∈V, t∣2^seed+1 → ∀ p∈V, ¬t∣p+1) (ha : seed%4=2)
    (simple : ∀ p∈V, ∀ t∈V, ¬t*t∣p+1)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) : False := by
  let out := remainder V K
  have laws : Laws V K out := laws_of_seed nd kn known child unique seedExclusive ha
  have hF : 0<exceptionalFloor := by decide +kernel
  have positive (t : Nat) (ht : t∈V) : 0<t := Nat.lt_trans Nat.zero_lt_one (ordinary t ht).1.1
  apply Support26407BranchValues.exclude checked laws ordinary simple _ hu hv balance
  intro q hq
  have floor := Support26407PackingFloor.outside_gt_floor (Nat.lt_of_lt_of_le hF hu)
    (Nat.lt_of_lt_of_le hF hv) V K out positive laws.parts hq balance
  refine ⟨Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt checked.floor floor,floor⟩,?_⟩
  intro forbidden
  rcases List.mem_append.mp forbidden with old|no
  · exact (List.pairwise_append.mp (laws.parts.nodup_iff.mp nd)).2.2 q old q hq rfl
  · exact missing q no (outside_mem laws hq)

#print axioms contradict
end Support26407PredecessorPhysical
