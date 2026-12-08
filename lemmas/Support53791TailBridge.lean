import Support53791Tail
import Support53791Euler

namespace Erdos1052.Support53791

namespace Tail

/-- Consecutive vertices in an upward chain, using raw supplier divisibility. -/
def SupplierLinks (p : Nat) : List Nat → Prop
  | [] => True
  | q::qs => p < q ∧ p ∣ q+1 ∧ SupplierLinks q qs

theorem supplier_grows {p q : Nat} (incr : p < q) (dvd : p ∣ q+1) :
    2*(p-1) ≤ q-1 := by
  obtain ⟨k,hk⟩ := dvd
  have lower : 2 ≤ k := by
    by_cases zero : k=0
    · subst k; simp at hk
    by_cases one : k=1
    · subst k; simp at hk; omega
    omega
  have twice : p*2 ≤ q+1 := by
    rw [hk]
    exact Nat.mul_le_mul_left _ lower
  omega

theorem links_grow {p : Nat} {qs : List Nat} (s : SupplierLinks p qs) :
    Grows p qs := by
  induction qs generalizing p with
  | nil => trivial
  | cons q qs ih => exact ⟨supplier_grows s.1 s.2.1, ih s.2.2⟩

theorem Legal.of_supplier_links {Q : Nat} {charge : Nat → Nat} {c : Chain}
    (range : ∀ p ∈ c.vertices, C < p)
    (cost : ∀ p ∈ c.vertices, (p-1)*charge p = Q)
    (links : SupplierLinks c.leaf c.later) : Legal Q charge c :=
  ⟨range,cost,links_grow links⟩

end Tail

/-- Construct the physical Euler witness directly from a finite classified
supplier-chain partition and the physical Euler identity. -/
theorem physical_of_partition {ps actual binary prime41 tail Q charge}
    (partition : Tail.Partition (smallPrimes ps actual) tail Q charge)
    (qpos : 0 < Q) (binaryLower : 2^64 ≤ binary) (prime41Lower : 2^64 ≤ prime41)
    (catalogueRange : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 10^12)
    (balance : coreNum ps actual * ((binary+1)*(prime41+1)) * Force8191Euler.eulerNum tail =
      2*coreDen ps actual*(binary*prime41)*tail.prod) : PhysicalEuler ps actual :=
  ⟨{ binary, prime41, tail, common := Q, charge, binaryLower, prime41Lower, catalogueRange,
     tailRange := fun _ h => (Tail.vertex_cost partition h).1,
     commonPos := qpos, chargeExact := fun _ h => (Tail.vertex_cost partition h).2,
     tailBound := Tail.unrounded partition, balance }⟩

end Erdos1052.Support53791
