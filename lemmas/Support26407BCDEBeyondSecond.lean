prelude
import Support26407BCDEBeyondFloor

namespace Support26407BCDEBeyondSecond
open Force8191Euler Support26407PackingPhysical Support26407PackingMass
open Support26407PredecessorForcing Repeated41TailRows

/-- Three possible next ordinary factors from the supplier alternatives. -/
def alternatives : List Nat := [92594535421,137437872127,225618225631]

/-- The known 35-element core after including the selected supplier. -/
def enlarged (p : Nat) : List Nat := Support26407BCDEBeyondFloor.core ++ [p]

def cutoff (p : Nat) : Nat :=
  eulerNum (enlarged p) / (2 * (enlarged p).prod - eulerNum (enlarged p))

theorem exact_cutoffs : cutoff 92594535421 = 1496822541061 ∧
    cutoff 137437872127 = 238558700786 ∧ cutoff 225618225631 = 142134506268 := by
  decide +kernel

private theorem facts {p : Nat} (hp : p ∈ alternatives) :
    (enlarged p).Nodup ∧ (enlarged p).length = 35 ∧ 142134506268 ≤ cutoff p ∧
    eulerNum (enlarged p) * ((exceptionalFloor+1)*(exceptionalFloor+1)) * L <
      (2 * (enlarged p).prod * (exceptionalFloor*exceptionalFloor)) * (L-0) := by
  simp only [alternatives, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel

private theorem positive {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (q : Nat) (hq : q ∈ V) : 0 < q :=
  Nat.lt_trans Nat.zero_lt_one (h.ordinary q hq).1.1

/-- A selected supplier and the original 34 entries still do not exhaust
the physical support, even at the largest allowed exceptional multipliers. -/
theorem remainder_ne_nil {V : List Nat} {u v seed p : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (hp : p ∈ alternatives) (pv : p ∈ V) :
    remainder V (enlarged p) ≠ [] := by
  intro empty
  have cert := facts hp
  have part := split V (enlarged p) cert.1 (add_known known pv)
  rw [empty] at part
  exact Support26407PackingMass.exclude (U := 0) (D := 1) h.binaryFloor h.otherFloor
    V (enlarged p) [] (positive h) part (by decide) (fun _ => 0)
    (by simp) (by decide +kernel) cert.2.2.2 h.balance

/-- Every ordinary prime outside one selected 35-element core exceeds that
core's own exact Euler cutoff. -/
theorem outside_bound {V : List Nat} {u v seed p q : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (hp : p ∈ alternatives) (pv : p ∈ V)
    (qv : q ∈ V) (fresh : q ∉ enlarged p) : cutoff p < q := by
  have part := split V (enlarged p) (facts hp).1 (add_known known pv)
  have out := (List.mem_append.mp (part.mem_iff.mp qv)).resolve_left fresh
  have hf : 0 < exceptionalFloor := by decide +kernel
  exact Support26407PackingFloor.outside_gt_floor
    (Nat.lt_of_lt_of_le hf h.binaryFloor) (Nat.lt_of_lt_of_le hf h.otherFloor)
    V (enlarged p) _ (positive h) part out h.balance

/-- After each individual supplier choice, there is a different ordinary
prime above the appropriate exact cutoff and hence above 142134506268. -/
theorem exists_after {V : List Nat} {u v seed p : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V) (hp : p ∈ alternatives) (pv : p ∈ V) :
    ∃ q ∈ V, q ∉ enlarged p ∧ PrimeDivisors q ∧ cutoff p < q ∧ 142134506268 < q := by
  obtain ⟨q, qs, eq⟩ := List.exists_cons_of_ne_nil (remainder_ne_nil h known hp pv)
  have mem : q ∈ remainder V (enlarged p) := by rw [eq]; exact List.mem_cons_self
  have laws := Support26407FactorSupport.laws_of_seed h.distinct (facts hp).1
    (add_known known pv) h.child h.unique h.seedExclusive h.binaryCongruence
  have qv := Support26407FactorSupport.outside_mem laws mem
  have fresh := Support26407FactorSupport.out_not_core laws mem
  have bound := outside_bound h known hp pv qv fresh
  exact ⟨q, qv, fresh, (h.ordinary q qv).1, bound, Nat.lt_of_le_of_lt (facts hp).2.2.1 bound⟩

/-- The physical support must contain at least 36 distinct ordinary primes
under the three-way alternative. -/
theorem support_length {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : Support26407BCDEBeyondFloor.core ⊆ V)
    (choice : 92594535421 ∈ V ∨ 137437872127 ∈ V ∨ 225618225631 ∈ V) :
    36 ≤ V.length := by
  obtain ⟨p, hp, pv⟩ : ∃ p ∈ alternatives, p ∈ V := by
    rcases choice with h₁ | h₂ | h₃
    · exact ⟨92594535421, by decide, h₁⟩
    · exact ⟨137437872127, by decide, h₂⟩
    · exact ⟨225618225631, by decide, h₃⟩
  have cert := facts hp
  have part := (split V (enlarged p) cert.1 (add_known known pv)).length_eq
  rw [List.length_append, cert.2.1] at part
  have nonempty := List.length_pos_iff.mpr (remainder_ne_nil h known hp pv)
  omega

#print axioms exact_cutoffs
#print axioms remainder_ne_nil
#print axioms outside_bound
#print axioms exists_after
#print axioms support_length
end Support26407BCDEBeyondSecond
