import lemmas.SunPrimeTableTransportA639

/-!
# Exact transport between the two original ordered Sun tables

Every use of a witness, its decoder and the assigned forbidden residue is identical
on the two sides of the equivalence.
-/

namespace SunPrimeTableTransportA639Contract

universe u

/-- Both original lists agree in order and multiplicity. -/
theorem rows_eq :
    SunPeelingCertificateA639.rows = SunPrimeOrderData062e.rows :=
  SunPrimeTableTransportA639.rows_eq

/-- Membership is preserved for every pair. -/
theorem mem_rows_iff (row : Nat × Nat) :
    row ∈ SunPeelingCertificateA639.rows ↔ row ∈ SunPrimeOrderData062e.rows :=
  SunPrimeTableTransportA639.mem_rows_iff row

/-- The same witness list avoids all assigned residues in either presentation. -/
theorem avoids_rows_iff {α : Type u} (xs : List α) (decode : α → Nat)
    (forbidden : Nat → Nat) :
    (∀ x ∈ xs, ∀ row ∈ SunPeelingCertificateA639.rows,
      decode x % row.2 ≠ forbidden row.1 % row.2) ↔
    (∀ x ∈ xs, ∀ row ∈ SunPrimeOrderData062e.rows,
      decode x % row.2 ≠ forbidden row.1 % row.2) :=
  SunPrimeTableTransportA639.avoids_rows_iff xs decode forbidden

end SunPrimeTableTransportA639Contract
