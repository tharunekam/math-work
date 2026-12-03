import generic.CompiledGeneric
import pencils.PencilComponents

namespace MobiusAlignment

open Polynomial
open scoped Polynomial

theorem exists_regularCriticalData (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : Fin n → ℂ, RegularCriticalData x y := by
  obtain ⟨P,hPm,hPd,hPs,hQs,hQd⟩ := exists_separable_gram n hn
  let Q := gramOfPolynomial n P
  have hQdeg : Q.natDegree = 2*(n-2) := hQd.trans (by omega)
  obtain ⟨L,hLd,hHd,hHs,hHP,hHQ,hHL⟩ :=
    exists_separable_critical Q P (n-2) (by omega) hQdeg hQs hPm.ne_zero
  apply exists_regularCriticalData_of_polynomials hn P L Q (pencilCritical L Q)
    hPm hPd hPs hLd.le _ rfl hQdeg hQs (hHd.trans (by omega)) hHs hHP hHQ hHL
  simp only [Q, gramOfPolynomial, map_sub, map_one]

end MobiusAlignment
