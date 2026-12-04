import CollinearRare

namespace Erdos132.CollinearRare
open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances minRareCount)

private noncomputable def unitVector : Plane := PiLp.single 2 (0 : Fin 2) (1 : ℝ)
private noncomputable def point (i : ℕ) : Plane := (i : ℝ) • unitVector

private theorem point_dist (i j : ℕ) : dist (point i) (point j) = |(i : ℝ) - (j : ℝ)| := by
  simp [point, dist_eq_norm, ← sub_smul, norm_smul, unitVector, Real.norm_eq_abs]

private theorem point_injective : Function.Injective point := by
  intro i j he
  have h := point_dist i j
  rw [he, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at h
  exact_mod_cast h

/-- Equally spaced points attain the collinear lower bound for each cardinality. -/
theorem progression_attains (n : ℕ) :
    ∃ A : Finset Plane, A.card = n ∧ Collinear ℝ (A : Set Plane) ∧
      (rareDistances A).card = n - 1 := by
  classical
  let A := (range n).image point
  have hcA : A.card = n := by simp [A, Finset.card_image_of_injective _ point_injective]
  have hc : Collinear ℝ (A : Set Plane) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨0,unitVector,?_⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨(i : ℝ), by simp [point]⟩
  refine ⟨A,hcA,hc,le_antisymm ?_ (hcA ▸ pred_card_le_rare A hc)⟩
  let D := (Finset.Ico 1 n).image (fun k : ℕ => (k : ℝ))
  have hsub : rareDistances A ⊆ D := by
    rw [rare_eq_realized A hc]
    intro d hd
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    have hij : i ≠ j := fun he => hne (congrArg point he)
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    by_cases h : i ≤ j
    · refine mem_image.mpr ⟨j-i, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [point_dist, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
      ring
    · have h' : j ≤ i := by omega
      refine mem_image.mpr ⟨i-j, mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      rw [point_dist, Nat.cast_sub h', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
  have hD : D.card ≤ n - 1 := by
    calc D.card ≤ (Finset.Ico 1 n).card := Finset.card_image_le
         _ = n - 1 := Nat.card_Ico _ _
  exact (card_le_card hsub).trans hD

theorem minRareCount_le_pred (n : ℕ) : minRareCount n ≤ n-1 := by
  obtain ⟨A,hA,_,h⟩ := progression_attains n
  unfold minRareCount
  apply Nat.sInf_le
  exact ⟨A,hA,h⟩

end Erdos132.CollinearRare

#print axioms Erdos132.CollinearRare.progression_attains
#print axioms Erdos132.CollinearRare.minRareCount_le_pred
