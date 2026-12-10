import lemmas.SunPeelingCertificateA639
import lemmas.SunPrimeOrderData062e

/-!
# One ordered table for the Sun peeling and prime-order arguments

The finite schedule and the prime-order proof use two separately named
lists. This module identifies those original declarations as ordered lists,
including all repeated moduli. The transport below changes neither the
witnesses nor their decoder or assigned forbidden residues.

Original finite sieve: sess-20261208-1450-91c7b2.
Prime-order data: sess-20261210-0106-062e.
Counting certificate and this interface: sess-20261210-0037-a639.

No simultaneous survivor, arithmetic realization, or registered conjecture
is asserted here.
-/

namespace SunPrimeTableTransportA639

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
/-- The two original 575-row declarations agree in order and multiplicity. -/
theorem rows_eq :
    SunPeelingCertificateA639.rows = SunPrimeOrderData062e.rows := by
  rfl

/-- A prime/modulus pair occurs in one original table exactly when it occurs in the other. -/
theorem mem_rows_iff (row : Nat × Nat) :
    row ∈ SunPeelingCertificateA639.rows ↔ row ∈ SunPrimeOrderData062e.rows := by
  rw [rows_eq]

/-- Transfer avoidance for the same list of witnesses, decoder, and forbidden family.
No witness or cardinality hypothesis is added, and the list itself is unchanged. -/
theorem avoids_rows_iff {α : Type*} (xs : List α) (decode : α → Nat)
    (forbidden : Nat → Nat) :
    (∀ x ∈ xs, ∀ row ∈ SunPeelingCertificateA639.rows,
      decode x % row.2 ≠ forbidden row.1 % row.2) ↔
    (∀ x ∈ xs, ∀ row ∈ SunPrimeOrderData062e.rows,
      decode x % row.2 ≠ forbidden row.1 % row.2) := by
  rw [rows_eq]

end SunPrimeTableTransportA639
