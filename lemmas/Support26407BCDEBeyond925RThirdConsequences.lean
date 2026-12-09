prelude
import Support26407BCDEBeyond925RForcing
import Support26407BCDEBeyond925RThird

namespace Support26407BCDEBeyond925RThirdConsequences
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Repeated41TailRows

/-- Ordinary suppliers following 225618225631 and its forced successor 451236451261. -/
def options : List Nat := [740756237461,1481512583167,289075604863]

def extension (p : Nat) := Support26407BCDEBeyondFloor.core ++ [225618225631,451236451261,p]

def cutoff (p : Nat) := eulerNum (extension p) / (2 * (extension p).prod - eulerNum (extension p))

theorem exact_cutoffs : options.map cutoff = [288227261773,241285353995,735211098939] := by
  decide +kernel

private theorem facts {z : Nat} (hz : z ∈ options) :
    (extension z).Nodup ∧ (extension z).length = 37 ∧ 241285353995 ≤ cutoff z ∧
    eulerNum (extension z) * ((exceptionalFloor+1)*(exceptionalFloor+1)) * L <
      (2 * (extension z).prod * (exceptionalFloor*exceptionalFloor)) * (L-0) := by
  simp only [options, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl <;> decide +kernel

/-- From the 34-member core and 225618225631, an additional supplier occurs
in the explicit three-element list beyond the forced 451236451261. -/
theorem chain {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (a : 225618225631 ∈ V) :
    ∃ z ∈ options, extension z ⊆ V := by
  have b := Support26407BCDEBeyond925RForcing.force451236451261 h known a
  have ext := add_known (add_known known a) b
  have hit : ∃ z ∈ options, z ∈ V := by
    apply Classical.byContradiction
    intro absent
    apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyond925RThird.checked
      h.distinct (by decide +kernel) ext _ h.binaryFloor h.otherFloor h.ordinary h.child
      h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
    exact fun z hz mem => absent ⟨z,hz,mem⟩
  obtain ⟨z,hz,mem⟩ := hit
  exact ⟨z,hz,add_known ext mem⟩

/-- At least 38 ordinary primes occur, with a new ordinary prime above
the exact floor of the selected 37-member extension. -/
theorem support {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (a : 225618225631 ∈ V) :
    38 ≤ V.length ∧ ∃ z ∈ options, extension z ⊆ V ∧
    ∃ q ∈ V, q ∉ extension z ∧ PrimeDivisors q ∧ cutoff z < q ∧ 241285353995 < q := by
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

#print axioms exact_cutoffs
#print axioms chain
#print axioms support
end Support26407BCDEBeyond925RThirdConsequences
