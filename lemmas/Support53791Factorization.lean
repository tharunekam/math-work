import Support53791RuleInstance
import Support53791FactorBlock0
import Support53791FactorBlock1
import Support53791FactorBlock2
import Support53791FactorBlock3
import Support53791FactorBlock4

/-! Successor factorization and transfer from prime-valued arithmetic laws
to the concrete supplier hypotheses. -/
namespace Erdos1052.Support53791.Instance
open FactorCertificate

set_option maxRecDepth 16384

private theorem factorRow (i : Nat) (hi : i < 305) : FactorRow i :=
  (join band0 (join band1 (join band2 (join band3 band4)))) i (Nat.zero_le i) hi

/-- Full factorization with the actual binary and 41 exponents, including an
odd cofactor prime to 41 and distinct ordinary child indices. -/
theorem successor_factorization {i : Nat} (hi : i < 305) :
    primeValue i+1 = 2^binaryMultiplicity i * 41^fortyOneMultiplicity i * ordinaryPart i ∧
    0 < binaryMultiplicity i ∧ ordinaryPart i % 2 = 1 ∧ ordinaryPart i % 41 ≠ 0 ∧
    (kidIdx i).Nodup := by
  obtain ⟨e,b,o,f,_,n,_,_⟩ := factorRow i hi
  exact ⟨e,b,o,f,n⟩

/-- A direct edge in the decision certificate is a genuine ordinary divisor of
the supplier's successor. All such children are at smaller catalogue indices. -/
theorem direct_child_divides {i j : Nat} (hi : i<305) (edge : Has (direct i) j) :
    j < i ∧ primeValue j ∣ primeValue i+1 := by
  obtain ⟨_,_,_,_,hm,_,_,children⟩ := factorRow i hi
  rw [hm] at edge
  exact of_decide_eq_true (List.all_eq_true.mp children j ((mask_position _ _).1 edge))

private theorem primeValue_lt {i j : Nat} (lt : i<j) (bound : j<305) : primeValue i < primeValue j := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨_,_,_,_,_,_,step,_⟩ := factorRow j (by omega)
    by_cases eq : i=j
    · exact eq ▸ step bound
    · exact Nat.lt_trans (ih (by omega) (by omega)) (step bound)

private theorem primeValue_inj {i j : Nat} (hi : i<305) (hj : j<305)
    (same : primeValue i = primeValue j) : i=j := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim ((Nat.ne_of_lt (primeValue_lt lt hj)) same)
  · exact eq
  · exact False.elim ((Nat.ne_of_lt (primeValue_lt gt hi)) same.symm)

private theorem primeValue_mem {i : Nat} (hi : i<305) : primeValue i ∈ primes := by
  have len : primes.length=305 := by decide +kernel
  have live : i < primes.length := len ▸ hi
  simpa only [primeValue, valueTable, List.getElem?_toArray, List.getElem?_eq_getElem live, Option.getD_some] using List.getElem_mem live

def baselineValues : List Nat := [3,5,7,13,127,163,1303,3301,3361,8191]

private theorem baselineIdentity :
    base = positionMask baseIdx ∧
    baseIdx.all (fun i => decide (i<305 ∧ primeValue i ∈ baselineValues)) = true := by
  decide +kernel

/-- Transfer from actual ordinary occurrences stated for numerical prime values.
The three arithmetic hypotheses apply to divisibility, independently of the graph
tables used in the finite classification. -/
theorem supplierLaws_of_divisibility (actual : Nat) (occurs : Nat → Prop)
    (bounded : ∀ i, Has actual i → i < 305)
    (represents : ∀ i, i<305 → (Has actual i ↔ occurs (primeValue i)))
    (known : ∀ p ∈ baselineValues, occurs p) (onArm : occurs 53791) (offArm : ¬ occurs 41983)
    (ordinary : ∀ p q, occurs p → q ∈ primes → q ∣ p+1 → occurs q)
    (unique : ∀ p r q, occurs p → occurs r → q ∈ primes → q ∣ p+1 → q ∣ r+1 → p=r)
    (fiveReserved : ∀ p, occurs p → ¬ 5 ∣ p+1) : SupplierLaws supplierData actual := by
  have armBound : arm<305 := by decide
  have absentBound : absent<305 := by decide
  have armValue : primeValue arm = 53791 := by decide +kernel
  have absentValue : primeValue absent = 41983 := by decide +kernel
  have reservedValue : primeValue reserved = 5 := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Sub base actual
    apply sub_iff.mpr
    intro i h
    rw [baselineIdentity.1] at h
    have hi := of_decide_eq_true (List.all_eq_true.mp baselineIdentity.2 i ((mask_position _ _).1 h))
    exact (represents i hi.1).2 (known _ hi.2)
  · exact (represents arm armBound).2 (armValue ▸ onArm)
  · intro h
    have phys := (represents absent absentBound).1 h
    rw [absentValue] at phys
    exact offArm phys
  · intro i j h edge
    have hi := bounded i h
    obtain ⟨lt,dvd⟩ := @direct_child_divides i j hi edge
    have hj := Nat.lt_trans lt hi
    exact (represents j hj).2 (ordinary _ _ ((represents i hi).1 h) (primeValue_mem hj) dvd)
  · intro i r j h k e f
    have hi := bounded i h
    have hr := bounded r k
    obtain ⟨lt,di⟩ := @direct_child_divides i j hi e
    have dr := (@direct_child_divides r j hr f).2
    exact primeValue_inj hi hr (unique _ _ _ ((represents i hi).1 h) ((represents r hr).1 k)
      (primeValue_mem (Nat.lt_trans lt hi)) di dr)
  · intro i h edge
    have hi := bounded i h
    have divisor := (@direct_child_divides i reserved hi edge).2
    exact fiveReserved _ ((represents i hi).1 h) (reservedValue ▸ divisor)

end Erdos1052.Support53791.Instance
