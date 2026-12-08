import UniformScalarProbe

open Finset Classical
open scoped BigOperators

namespace E138Regularity.PhysicalProbeSampling

/-- One scalar functional detects all of the prescribed nonzero
interpolation discrepancies at all but a bounded number of physical sites.
The candidate sets may be completely different at different sites. -/
theorem one_probe_for_local_interpolation {X I K : Type*}
    [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Field K] [Fintype K] [DecidableEq K]
    (D : X → Finset (I → K)) (L : ℕ) (size : ∀ x, (D x).card ≤ L)
    (live : ∀ x v, v ∈ D x → v ≠ 0) :
    ∃ a : I → K, Fintype.card K *
      (univ.filter (fun x : X => ∃ v ∈ D x, markProbeEval v a = 0)).card ≤
      Fintype.card X * L := by
  classical
  let missed (x : X) (a : I → K) := ∃ v ∈ D x, markProbeEval v a = 0
  let sites (a : I → K) := univ.filter (fun x : X => missed x a)
  let probes (x : X) := univ.filter (fun a : I → K => missed x a)
  have localCount (x : X) : Fintype.card K * (probes x).card ≤ L * Fintype.card (I → K) := by
    have bound := bad_original_scalar_probes (D x) ({0} : Finset K) (live x)
    have estimate : Fintype.card K * (probes x).card ≤ (D x).card * Fintype.card (I → K) := by
      simpa [probes, missed] using bound
    exact estimate.trans (Nat.mul_le_mul_right _ (size x))
  have swap : (∑ a, (sites a).card) = ∑ x, (probes x).card := by
    calc
      _ = ∑ a : I → K, ∑ x : X, if missed x a then 1 else 0 := by simp [sites]
      _ = ∑ x : X, ∑ a : I → K, if missed x a then 1 else 0 := Finset.sum_comm
      _ = _ := by simp [probes]
  have global : (∑ a : I → K, Fintype.card K * (sites a).card) ≤
      ∑ _a : I → K, Fintype.card X * L := calc
    _ = Fintype.card K * ∑ a, (sites a).card := by rw [mul_sum]
    _ = ∑ x, Fintype.card K * (probes x).card := by rw [swap, mul_sum]
    _ ≤ ∑ _x : X, L * Fintype.card (I → K) := sum_le_sum (fun x _ => localCount x)
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty global
  exact ⟨a, ha⟩

/-- If the chosen scalar test detects the actual interpolation error,
its scalar linear relation lifts to the true vector relation. -/
theorem lift_detected_physical_interpolation {I K V : Type*}
    [Fintype I] [Field K] [AddCommGroup V] [Module K V] (probe : V →ₗ[K] K)
    (x : V) (a : I → K) (v : I → V)
    (detect : probe (x - ∑ i, a i • v i) = 0 → x - ∑ i, a i • v i = 0)
    (fit : probe x = ∑ i, a i * probe (v i)) : x = ∑ i, a i • v i := by
  apply sub_eq_zero.mp
  apply detect
  simp [map_sub, fit, map_sum, map_smul, smul_eq_mul]

end E138Regularity.PhysicalProbeSampling
