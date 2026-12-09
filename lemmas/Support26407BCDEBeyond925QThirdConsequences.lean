prelude
import Support26407BCDEBeyondSecondChoice
import Support26407BCDEBeyond925Q289075604863Third
import Support26407BCDEBeyond925Q370378118731Third

namespace Support26407BCDEBeyond925QThirdConsequences
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Support26407BCDEBeyondFloor Repeated41TailRows

/-- At least one of the listed third-stage primes occurs after these two suppliers. -/
theorem from289075604863 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (a : 137437872127 ∈ V) (hp : 289075604863 ∈ V) :
    ∃ q ∈ ([1481512583167, 1804423130623, 4541118036991] : List Nat), q ∈ V := by
  apply Classical.byContradiction
  intro absent
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925Q289075604863Third.checked
    h.distinct (by decide +kernel) (add_known (add_known known a) hp) _ h.binaryFloor h.otherFloor
    h.ordinary h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
  exact fun q hq mem => absent ⟨q,hq,mem⟩

/-- At least one of the listed third-stage primes occurs after these two suppliers. -/
theorem from370378118731 {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (a : 137437872127 ∈ V) (hp : 370378118731 ∈ V) :
    ∃ q ∈ ([740756237461, 1481512583167] : List Nat), q ∈ V := by
  apply Classical.byContradiction
  intro absent
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925Q370378118731Third.checked
    h.distinct (by decide +kernel) (add_known (add_known known a) hp) _ h.binaryFloor h.otherFloor
    h.ordinary h.child h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
  exact fun q hq mem => absent ⟨q,hq,mem⟩

/-- The complete pairs of second and third suppliers in this branch. -/
def pairs : List (Nat × Nat) := [(289075604863,1481512583167), (289075604863,1804423130623), (289075604863,4541118036991), (370378118731,740756237461), (370378118731,1481512583167)]

def extension (z : Nat × Nat) := Support26407BCDEBeyondFloor.core ++ [137437872127,z.1,z.2]

def cutoff (z : Nat × Nat) := eulerNum (extension z) / (2 * (extension z).prod - eulerNum (extension z))

private theorem facts {z : Nat × Nat} (hz : z ∈ pairs) :
    (extension z).Nodup ∧ (extension z).length = 37 ∧ 1224123474362 ≤ cutoff z ∧
    eulerNum (extension z) * ((exceptionalFloor+1)*(exceptionalFloor+1)) * L <
      (2 * (extension z).prod * (exceptionalFloor*exceptionalFloor)) * (L-0) := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- One of the five paired chains is contained in the physical support. -/
theorem chain {V : List Nat} {u v seed : Nat} (h : Support V u v seed) (known : Support26407BCDEBeyondFloor.core ⊆ V)
    (a : 137437872127 ∈ V) : ∃ z ∈ pairs, extension z ⊆ V := by
  obtain ⟨b, allowed, mem⟩ := Support26407BCDEBeyondSecondChoice.fromQ h known a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl
  · obtain ⟨q, qs, qv⟩ := from289075604863 h known a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at qs
    rcases qs with rfl | rfl | rfl
    · exact ⟨(289075604863,1481512583167), by decide, add_known (add_known (add_known known a) mem) qv⟩
    · exact ⟨(289075604863,1804423130623), by decide, add_known (add_known (add_known known a) mem) qv⟩
    · exact ⟨(289075604863,4541118036991), by decide, add_known (add_known (add_known known a) mem) qv⟩
  · obtain ⟨q, qs, qv⟩ := from370378118731 h known a mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at qs
    rcases qs with rfl | rfl
    · exact ⟨(370378118731,740756237461), by decide, add_known (add_known (add_known known a) mem) qv⟩
    · exact ⟨(370378118731,1481512583167), by decide, add_known (add_known (add_known known a) mem) qv⟩

/-- At least 38 ordinary primes occur. Beyond a classified 37-prime subset,
another ordinary prime exceeds its exact Euler cutoff and hence 1224123474362. -/
theorem support {V : List Nat} {u v seed : Nat} (h : Support V u v seed) (known : Support26407BCDEBeyondFloor.core ⊆ V)
    (a : 137437872127 ∈ V) : 38 ≤ V.length ∧
    ∃ z ∈ pairs, extension z ⊆ V ∧ ∃ q ∈ V, q ∉ extension z ∧ PrimeDivisors q ∧
      cutoff z < q ∧ 1224123474362 < q := by
  obtain ⟨z,hz,sub⟩ := chain h known a
  have cert := facts hz
  have part := split V (extension z) cert.1 sub
  have pos (q : Nat) (hq : q ∈ V) : 0 < q := Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1
  have ne : remainder V (extension z) ≠ [] := by
    intro empty
    have eq := part
    rw [empty] at eq
    exact Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
      V (extension z) [] pos eq (by decide) (fun _ => 0) (by simp) (by decide +kernel) cert.2.2.2 h.balance
  have len := part.length_eq
  rw [List.length_append, cert.2.1] at len
  have positiveLength := List.length_pos_iff.mpr ne
  refine ⟨by omega, z,hz,sub,?_⟩
  obtain ⟨q,qs,eq⟩ := List.exists_cons_of_ne_nil ne
  have outside : q ∈ remainder V (extension z) := by rw [eq]; exact List.mem_cons_self
  have laws := Support26407FactorSupport.laws_of_seed h.distinct cert.1 sub h.child h.unique h.seedExclusive h.binaryCongruence
  have mem := Support26407FactorSupport.outside_mem laws outside
  have fresh := Support26407FactorSupport.out_not_core laws outside
  have hf : 0 < exceptionalFloor := by decide +kernel
  have bound : cutoff z < q := Support26407PackingFloor.outside_gt_floor
    (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
    V (extension z) _ pos part outside h.balance
  exact ⟨q,mem,fresh,(h.ordinary q mem).1,bound,Nat.lt_of_le_of_lt cert.2.2.1 bound⟩

#print axioms from289075604863
#print axioms from370378118731
#print axioms chain
#print axioms support
end Support26407BCDEBeyond925QThirdConsequences
