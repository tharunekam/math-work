import FaceFan
import Midpoint

/-! Normalized cone certificates give barycentric coordinates for an archived simplex. -/
namespace W160FaceFan

open scoped BigOperators

/-- A list cone gives nonnegative coefficients in any finite family containing its vertices.
A repeated vertex may contribute its mass more than once to the same coefficient. -/
theorem coefficients_of_cone {I X : Type*} [Fintype I] (V : I → X → ℝ)
    {vs : List (X → ℝ)} {w : X → ℝ} (cert : Cone X vs w) :
    (∀ u ∈ vs, ∃ j, V j = u) →
      ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ x, (∑ i, a i * V i x) = w x := by
  classical
  induction cert with
  | nil =>
    intro _
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro x
    simp
  | @cons vs z u t ht _tail ih =>
    intro included
    obtain ⟨j, hj⟩ := included u (by simp)
    obtain ⟨a, ha, coord⟩ := ih (fun y hy => included y (List.mem_cons_of_mem _ hy))
    refine ⟨fun i => a i + (if i = j then t else 0), ?_, ?_⟩
    · intro i
      by_cases h : i = j
      · simpa [h] using add_nonneg (ha i) ht
      · simpa [h] using ha i
    · intro x
      have term (i : I) :
          (a i + (if i = j then t else 0)) * V i x =
            a i * V i x + (if i = j then t * u x else 0) := by
        by_cases h : i = j
        · subst i
          simp [hj, add_mul]
        · simp [h]
      calc
        (∑ i, (a i + (if i = j then t else 0)) * V i x) =
            ∑ i, (a i * V i x + (if i = j then t * u x else 0)) :=
          Finset.sum_congr rfl (fun i _ => term i)
        _ = z x + t * u x := by simp [Finset.sum_add_distrib, coord x]
        _ = _ := add_comm _ _

/-- Equal unit mass converts a conic representation to the project's simplex cover. -/
theorem covers_of_cone {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] (V : I → X → ℝ)
    {vs : List (X → ℝ)} {w : X → ℝ} (unitV : ∀ i, (∑ x, V i x) = 1)
    (unitW : (∑ x, w x) = 1) (cert : Cone X vs w)
    (included : ∀ u ∈ vs, ∃ j, V j = u) : W160Subdivision.Covers V w := by
  classical
  obtain ⟨a, ha, coord⟩ := coefficients_of_cone V cert included
  refine ⟨a, ha, ?_, coord⟩
  calc
    (∑ i, a i) = ∑ i, a i * (∑ x, V i x) := by simp [unitV]
    _ = ∑ i, ∑ x, a i * V i x := by simp only [Finset.mul_sum]
    _ = ∑ x, ∑ i, a i * V i x := by rw [Finset.sum_comm]
    _ = ∑ x, w x := Finset.sum_congr rfl (fun x _ => coord x)
    _ = 1 := unitW

/-- The fan may list the vertices of an archived simplex in any order. -/
theorem covers_of_permuted_cone {n : ℕ} {X : Type*} [Fintype X]
    (V : Fin n → X → ℝ) {w : X → ℝ} (unitV : ∀ i, (∑ x, V i x) = 1)
    (unitW : (∑ x, w x) = 1)
    (witness : ∃ vs : List (X → ℝ), vs.Perm (List.ofFn V) ∧ Cone X vs w) :
    W160Subdivision.Covers V w := by
  obtain ⟨vs, perm, cert⟩ := witness
  exact covers_of_cone V unitV unitW cert fun u hu => List.mem_ofFn.mp (perm.mem_iff.mp hu)

end W160FaceFan

#print axioms W160FaceFan.covers_of_permuted_cone
