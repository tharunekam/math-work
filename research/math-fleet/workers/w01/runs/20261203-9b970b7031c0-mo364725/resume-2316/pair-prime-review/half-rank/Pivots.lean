import ApexSlice
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace W01MO364725.PairPrime.HalfRank
open OMA.S_mo_364725 OMA.R_mo_364725_R1
open Submodule Module
open scoped BigOperators

def incidence {m : ℕ} (K : Type*) [Field K] (r t : Finset (Fin m)) : K :=
  (bd (unitChain t) r : K)

theorem incidence_nonzero {m : ℕ} (K : Type*) [Field K] (r t : Finset (Fin m)) :
    incidence K r t ≠ 0 ↔ ∃ u : Fin m, u ∉ r ∧ t = insert u r := by
  classical
  constructor
  · intro h
    by_contra! no
    apply h
    have zero : bd (unitChain t) r = 0 := by
      unfold bd
      apply Finset.sum_eq_zero
      intro u hu
      simp [unitChain, no u (Finset.mem_sdiff.mp hu).2]
    simp [incidence, zero]
  · rintro ⟨u, hu, rfl⟩
    have he : bd (unitChain (insert u r)) r = sgn (insert u r) u := bd_unit_insert r hu
    have hq : (sgn (insert u r) u : K) * (sgn (insert u r) u : K) = 1 := by
      rw [← Int.cast_mul, sgn_square, Int.cast_one]
    intro hz
    change (bd (unitChain (insert u r)) r : K) = 0 at hz
    rw [he] at hz
    simp [hz] at hq

/-- A distinct chosen pivot for each column, with every other nonzero pivot strictly earlier,
    certifies independence over any field. -/
theorem triangular_independent {K Row Col : Type*} [Field K] [Fintype Col]
    (v : Col → Row → K) (pivot : Col → Row) (weight : Row → ℕ)
    (hd : ∀ i, v i (pivot i) ≠ 0)
    (ht : ∀ i j, i ≠ j → v j (pivot i) ≠ 0 → weight (pivot i) < weight (pivot j)) :
    LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i
  by_contra hi
  let s := Finset.univ.filter fun x => g x ≠ 0
  have hsi : i ∈ s := by simpa [s] using hi
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (fun x => weight (pivot x)) ⟨i,hsi⟩
  have hk' : g k ≠ 0 := by simpa [s] using hk
  have he : (∑ j, g j * v j (pivot k)) = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum (pivot k)
  rw [Finset.sum_eq_single k] at he
  · exact (mul_ne_zero hk' (hd k)) he
  · intro j _ hj
    by_cases hgj : g j = 0
    · simp [hgj]
    · have hmem : j ∈ s := by simpa [s] using hgj
      have hz : v j (pivot k) = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hmax j hmem)) (ht k j hj.symm hn)
      simp [hz]
  · simp

/-- Appending a nonzero pivot at a row that vanishes on every previously chosen column. -/
theorem insert_pivot {K Row Col : Type*} [Field K] (v : Col → Row → K)
    (I : Finset Col) (a : Col) (r : Row) (ha : a ∉ I) (hd : v a r ≠ 0)
    (hz : ∀ j ∈ I, v j r = 0) (hI : LinearIndepOn K v (I : Set Col)) :
    LinearIndepOn K v (insert a (I : Set Col)) := by
  classical
  apply (linearIndepOn_insert ha).2
  refine ⟨hI, ?_⟩
  have hs : span K (v '' (I : Set Col)) ≤ LinearMap.ker (LinearMap.proj r : (Row → K) →ₗ[K] K) := by
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact hz j hj
  intro hh
  exact hd (hs hh)

#print axioms incidence_nonzero
#print axioms triangular_independent
#print axioms insert_pivot
end W01MO364725.PairPrime.HalfRank
