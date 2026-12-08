import Support53791Conditional
import Support53791Factorization
import Support53791Projection
import Support53791TailBridge

namespace Erdos1052.Support53791.Instance

set_option maxRecDepth 16384

/-- The marked bits select exactly the catalogue positions up to the reporting cut. -/
theorem low_selector : selector (· ≤ 10^9) primes = low := by decide +kernel

/-- The mask-free list of all small actual ordinary primes uses catalogue order. -/
theorem filtered_of_rules {actual : Nat} (covered : Sub actual (2^primes.length-1))
    (rules : RuleSound actual initial blocked need ban down) (euler : PhysicalEuler primes actual) :
    (smallPrimes primes actual).filter (· ≤ 10^9) ∈ physicalPatterns := by
  rw [← projection, low_selector]
  exact numerical_of_rules covered rules euler

private theorem catalogueRange : ∀ p ∈ primes, 2 ≤ p ∧ p ≤ 10^12 := by
  have ok : primes.all (fun p => decide (2 ≤ p ∧ p ≤ 10^12)) = true := by decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp ok p hp)

private theorem cover_of_bounded {actual : Nat} (h : ∀ i, Has actual i → i<305) :
    Sub actual (2^primes.length-1) := by
  have len : primes.length=305 := by decide +kernel
  apply sub_iff.mpr
  intro i hi
  simp only [Has,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,len]
  exact h i hi

/-- Physical inputs needed to assemble the 53791 conclusion. The partition
records ordinary primes strictly above the catalogue cutoff of 10^12. -/
structure PhysicalConditions (actual : Nat) where
  occurs : Nat → Prop
  bounded : ∀ i, Has actual i → i < 305
  represents : ∀ i, i<305 → (Has actual i ↔ occurs (primeValue i))
  known : ∀ p ∈ baselineValues, occurs p
  onArm : occurs 53791
  offArm : ¬ occurs 41983
  ordinary : ∀ p q, occurs p → q ∈ primes → q ∣ p+1 → occurs q
  unique : ∀ p r q, occurs p → occurs r → q ∈ primes → q ∣ p+1 → q ∣ r+1 → p=r
  fiveReserved : ∀ p, occurs p → ¬ 5 ∣ p+1
  binary : Nat
  prime41 : Nat
  tail : List Nat
  Q : Nat
  charge : Nat → Nat
  partition : Tail.Partition (smallPrimes primes actual) tail Q charge
  qpos : 0 < Q
  binaryLower : 2^64 ≤ binary
  prime41Lower : 2^64 ≤ prime41
  balance : coreNum primes actual * ((binary+1)*(prime41+1)) * Force8191Euler.eulerNum tail =
    2*coreDen primes actual*(binary*prime41)*tail.prod

/-- The full ordinary-prime list, recorded in catalogue order below 10^12 and
then followed by every tail vertex, has one of the nine stated numerical projections. -/
theorem physical_numerical_of_rules {actual : Nat} (w : PhysicalConditions actual)
    (cert : SupplierLaws supplierData actual → RuleSound actual initial blocked need ban down) :
    ((smallPrimes primes actual) ++ w.tail).filter (· ≤ 10^9) ∈ physicalPatterns := by
  have supplier := supplierLaws_of_divisibility actual w.occurs w.bounded w.represents
    w.known w.onArm w.offArm w.ordinary w.unique w.fiveReserved
  have euler := physical_of_partition w.partition w.qpos w.binaryLower w.prime41Lower
    catalogueRange w.balance
  have removed : w.tail.filter (· ≤ 10^9) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    have larger := (Tail.vertex_cost w.partition hp).1
    change 10^12 < p at larger
    simpa only [decide_eq_true_eq] using (show ¬ p ≤ 10^9 by omega)
  rw [List.filter_append, removed, List.append_nil]
  exact filtered_of_rules (cover_of_bounded w.bounded) (cert supplier) euler

end Erdos1052.Support53791.Instance
