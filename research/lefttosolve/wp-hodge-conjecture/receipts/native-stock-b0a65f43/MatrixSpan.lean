import Mathlib.RingTheory.Ideal.Maps

namespace W863RepairChecks

theorem matrix_equations_kernel_step {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (T : Set R) :
    (∀ q ∈ T, f q = 0) ↔ Ideal.span T ≤ RingHom.ker f := by
  constructor
  · intro vanishes
    apply Ideal.span_le.mpr
    intro q hq
    exact (RingHom.mem_ker (f := f) (r := q)).mpr (vanishes q hq)
  · intro bounded q hq
    exact (RingHom.mem_ker (f := f) (r := q)).mp
      (bounded (Ideal.subset_span hq))

#print axioms W863RepairChecks.matrix_equations_kernel_step

end W863RepairChecks
