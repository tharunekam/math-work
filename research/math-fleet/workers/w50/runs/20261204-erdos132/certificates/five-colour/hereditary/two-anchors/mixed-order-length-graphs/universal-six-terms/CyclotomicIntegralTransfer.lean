import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

open Polynomial

namespace Erdos132.CyclotomicIntegralTransfer

/-- Transfer of an integer-polynomial zero by divisibility by Φ_n over ℤ. -/
theorem transfer {K F : Type*} [Field K] [CharZero K] [Field F] {n : ℕ}
    (hn : 0<n) {z : K} {g : F} (hz : IsPrimitiveRoot z n) (hg : IsPrimitiveRoot g n)
    (P : ℤ[X]) (zero : aeval z P = 0) : aeval g P = 0 := by
  have div : cyclotomic n ℤ ∣ P := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) zero
  obtain ⟨Q,hQ⟩ := div
  have root : aeval g (cyclotomic n ℤ) = 0 := by
    simpa [aeval_def, eval₂_eq_eval_map,IsRoot.def] using hg.isRoot_cyclotomic hn
  rw [hQ,map_mul,root,zero_mul]

end Erdos132.CyclotomicIntegralTransfer

#print axioms Erdos132.CyclotomicIntegralTransfer.transfer
