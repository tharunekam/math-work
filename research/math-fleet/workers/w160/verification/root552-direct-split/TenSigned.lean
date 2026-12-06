import TenSymmetry

namespace W160TenSigned
open W160TenPacket W160TenMeaning W160TenCover W160Subdivision
open scoped BigOperators

/-- Integer affine rows may be signed at individual endpoints.
Their mixture must have nonnegative coordinates at the weighting in question. -/
theorem signed_cover (src dst : Array ℕ) (e : V ≃ V)
    (D : ℕ) (positive : 0 < D) (C : V → V → ℤ)
    (integer_rows : ∀ i, (∑ k, C i k) = (D : ℤ) ∧ ∀ x : V,
      (∑ k : V, C i k * (digit src[k.val]! x.val : ℤ)) =
        (D : ℤ) * (digit dst[i.val]! (e x).val : ℤ))
    (a w : V → ℝ) (unit_sum : ∑ i, a i = 1)
    (coordinates : ∀ x, (∑ i, a i * mass dst i x) = w x)
    (nonnegative : ∀ k, 0 ≤ ∑ i, a i * (C i k : ℝ)) :
    Covers (mass src) (fun x => w (e x)) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast positive
  have row_sum (i : V) : (∑ k, (C i k : ℝ)) = (D : ℝ) := by
    exact_mod_cast (integer_rows i).1
  have row_coord (i x : V) :
      (∑ k, (C i k : ℝ) * mass src k x) = (D : ℝ) * mass dst i (e x) := by
    have h : (∑ k : V, (C i k : ℝ) * (digit src[k.val]! x.val : ℝ)) =
        (D : ℝ) * (digit dst[i.val]! (e x).val : ℝ) := by
      exact_mod_cast (integer_rows i).2 x
    simp only [mass, ← mul_div_assoc, ← Finset.sum_div, h]
  refine ⟨fun k => (∑ i, a i * (C i k : ℝ)) / D,
    fun k => div_nonneg (nonnegative k) hd.le, ?_, ?_⟩
  · rw [← Finset.sum_div, Finset.sum_comm]
    have swap : (∑ i, ∑ k, a i * (C i k : ℝ)) = ∑ i, a i * D :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, row_sum]
    rw [swap, ← Finset.sum_mul, unit_sum, one_mul, div_self hd.ne']
  · intro x
    calc
      (∑ k, ((∑ i, a i * (C i k : ℝ)) / D) * mass src k x) =
          (∑ k, (∑ i, a i * (C i k : ℝ)) * mass src k x) / D := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = (∑ i, a i * (∑ k, (C i k : ℝ) * mass src k x)) / D := by
        congr 1
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = (∑ i, a i * ((D : ℝ) * mass dst i (e x))) / D := by simp_rw [row_coord]
      _ = ∑ i, a i * mass dst i (e x) := by
        apply (div_eq_iff (ne_of_gt hd)).2
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = w (e x) := coordinates _

/-- An automorphism transports the sparse half of one real weighting. -/
theorem transfer_at (src : Array ℕ) (e : V ≃ V)
    (hrel : ∀ x y, rel (e x) (e y) ↔ rel x y) (good : Good src)
    (w : V → ℝ) (lifted : Covers (mass src) (fun x => w (e x))) :
    ∃ t : V → ℝ, (∀ x, 0 ≤ t x ∧ t x ≤ w x) ∧
      (∑ x, t x) = 1/2 ∧ W160Interpolation.edge rel t t ≤ 1/25 := by
  obtain ⟨t,ht,htotal,hedge⟩ := good (fun x => w (e x)) lifted
  refine ⟨fun x => t (e.symm x), fun x => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using ht (e.symm x)
  · exact (Equiv.sum_comp e.symm t).trans htotal
  · have cost : W160Interpolation.edge rel (fun x => t (e.symm x)) (fun x => t (e.symm x)) =
        W160Interpolation.edge rel t t := by
      unfold W160Interpolation.edge
      apply Fintype.sum_equiv e.symm
      intro x
      apply Fintype.sum_equiv e.symm
      intro y
      have he : rel x y ↔ rel (e.symm x) (e.symm y) := by
        simpa only [Equiv.apply_symm_apply] using hrel (e.symm x) (e.symm y)
      simp only [he]
    exact cost.le.trans hedge

end W160TenSigned
