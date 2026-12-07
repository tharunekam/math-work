import CubeLifting

namespace E138Regularity

open Finset

noncomputable def integerCubeMass (s M : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ c : IntegerCube s M, ∏ J : Finset (Fin s), f (c.val J).val

/-- Every cube leaving the support contributes zero. For the surviving cubes
the integer lift preserves every vertex, including repeated vertices. -/
theorem cyclic_eq_integer_mass {s P M : ℕ} (hp : 2*M < P+1)
    (f : ℕ → ℝ) (outside : ∀ t, M < t → f t = 0) :
    (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1),
        ∏ J : Finset (Fin s), f (x + ∑ i ∈ J, h i).val) =
      integerCubeMass s M f := by
  classical
  let weight (c : CyclicParameters s P) := ∏ J : Finset (Fin s), f (vertex c J).val
  change (∑ x : Fin (P+1), ∑ h : Fin s → Fin (P+1), weight (x,h)) = _
  rw [← Fintype.sum_prod_type]
  have support : ∀ c : CyclicParameters s P, (¬ ∀ J, (vertex c J).val ≤ M) → weight c = 0 := by
    intro c hc
    push Not at hc
    obtain ⟨J,hJ⟩ := hc
    exact Finset.prod_eq_zero (Finset.mem_univ J) (outside _ hJ)
  calc
    ∑ c : CyclicParameters s P, weight c =
        ∑ c : CyclicParameters s P, if (∀ J, (vertex c J).val ≤ M) then weight c else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          split_ifs with hc
          · rfl
          · exact support c hc
    _ = ∑ c : SupportedCube s P M, weight c.val := by
          rw [← Finset.sum_filter]
          apply Finset.sum_subtype
          intro c
          simp
    _ = integerCubeMass s M f := by
          unfold integerCubeMass
          apply Fintype.sum_equiv (supportedEquivInteger hp)
          intro c
          rfl

end E138Regularity
