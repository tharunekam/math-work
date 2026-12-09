prelude
import Support26407BCDETailConsequences

namespace Support26407BCDEBeyondFloor
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Repeated41TailRows

/-- The full 34-member core, including the three primes forced in the BCDE tail. -/
def core : List Nat := Support26407BCDETailConsequences.core ++ [14101229047,1375555903,46297267711]

theorem core_length : core.length = 34 := by decide +kernel

private theorem core_distinct : core.Nodup := by decide +kernel

/-- The strict Euler cutoff computed with the 34 known ordinary factors. -/
theorem euler_floor : eulerNum core / (2*core.prod-eulerNum core) = 87200263447 := by
  decide +kernel

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (p : Nat) (hp : p ∈ V) : 0 < p :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary p hp).1.1

/-- Even at the maximum exceptional multiplier allowed by the two floors,
the 34 ordinary factors alone give a product strictly smaller than two. -/
theorem remainder_ne_nil {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) : remainder V core ≠ [] := by
  intro empty
  have part := split V core core_distinct known
  rw [empty] at part
  exact Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V core [] (positive h) part (by decide) (fun _ => 0)
    (by simp) (by decide +kernel) (by decide +kernel) h.balance

/-- Every ordinary support prime outside the core is larger than 87200263447. -/
theorem outside_bound {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) {q : Nat} (hq : q ∈ V) (fresh : q ∉ core) :
    87200263447 < q := by
  have part := split V core core_distinct known
  have out : q ∈ remainder V core := (List.mem_append.mp (part.mem_iff.mp hq)).resolve_left fresh
  have hf : 0 < exceptionalFloor := by decide +kernel
  rw [← euler_floor]
  exact Support26407PackingFloor.outside_gt_floor
    (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
    V core _ (positive h) part out h.balance

/-- There is a further support prime, distinct from each listed prime, above the exact cutoff. -/
theorem exists_further_prime {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) : ∃ q ∈ V, q ∉ core ∧ PrimeDivisors q ∧ 87200263447 < q := by
  have ne := remainder_ne_nil h known
  obtain ⟨q, qs, splitOut⟩ := List.exists_cons_of_ne_nil ne
  have mem : q ∈ remainder V core := by rw [splitOut]; exact List.mem_cons_self
  have laws := Support26407FactorSupport.laws_of_seed h.distinct core_distinct known
    h.child h.unique h.seedExclusive h.binaryCongruence
  have qv := Support26407FactorSupport.outside_mem laws mem
  have fresh := Support26407FactorSupport.out_not_core laws mem
  exact ⟨q, qv, fresh, (h.ordinary q qv).1, outside_bound h known qv fresh⟩

/-- A physical support extending the BCDE core has at least 35 distinct ordinary primes. -/
theorem support_length {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) : 35 ≤ V.length := by
  have part := (split V core core_distinct known).length_eq
  rw [List.length_append, core_length] at part
  have nonempty := List.length_pos_iff.mpr (remainder_ne_nil h known)
  omega

#print axioms core_length
#print axioms euler_floor
#print axioms remainder_ne_nil
#print axioms outside_bound
#print axioms exists_further_prime
#print axioms support_length
end Support26407BCDEBeyondFloor
