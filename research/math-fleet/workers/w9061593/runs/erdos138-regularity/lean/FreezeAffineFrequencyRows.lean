import CubicInverseCore

open OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

/-- An affine list member on a horizontal index interval stays in the
height Bohr region when its two genuine character displacements are small.
The linear envelope gives the exact first- and second-order tolerances. -/
theorem affine_frequency_prefix_error {K : Type*} [Field K] [Fintype K]
    (α β : AddChar K ℂ) (q : K) (j k : ℕ) :
    ‖(α+j • β) (k • q)-1‖ ≤ (k:ℝ)*(‖α q-1‖+(j:ℝ)*‖β q-1‖) := by
  have mulBound : ‖α q*β (j • q)-1‖ ≤ ‖α q-1‖+‖β (j • q)-1‖ := by
    calc
      _ = ‖(α q-1)+α q*(β (j • q)-1)‖ := by congr 1; ring
      _ ≤ ‖α q-1‖+‖α q*(β (j • q)-1)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul,α.norm_apply,one_mul]
  have atOne : ‖(α+j • β) q-1‖ ≤ ‖α q-1‖+(j:ℝ)*‖β q-1‖ := by
    simp only [AddChar.add_apply,AddChar.nsmul_apply,←AddChar.map_nsmul_eq_pow]
    exact mulBound.trans (add_le_add_right (character_nsmul_distance β q j) _)
  exact (character_nsmul_distance (α+j • β) q k).trans
    (mul_le_mul_of_nonneg_left atOne (by positivity))

theorem freeze_all_affine_frequency_rows {I K : Type*} [Field K] [Fintype K]
    (α β : I → AddChar K ℂ) (q : K) (J L : ℕ)
    (budget : ∀ i, (L:ℝ)*‖α i q-1‖+((J:ℝ)*L)*‖β i q-1‖ ≤ 1) :
    ∀ i (j : Fin J) (k : Fin L), ‖(α i+j.val • β i) (k.val • q)-1‖ ≤ 1 := by
  intro i j k
  have jcap : (j.val:ℝ)≤J := by exact_mod_cast j.isLt.le
  have kcap : (k.val:ℝ)≤L := by exact_mod_cast k.isLt.le
  apply (affine_frequency_prefix_error (α i) (β i) q j.val k.val).trans
  calc
    _ ≤ (L:ℝ)*(‖α i q-1‖+(J:ℝ)*‖β i q-1‖) :=
      mul_le_mul kcap (add_le_add_right (mul_le_mul_of_nonneg_right jcap (norm_nonneg _)) _) (by positivity) (by positivity)
    _ = (L:ℝ)*‖α i q-1‖+((J:ℝ)*L)*‖β i q-1‖ := by ring
    _ ≤ _ := budget i

end E138Regularity.PhysicalProbeSampling
