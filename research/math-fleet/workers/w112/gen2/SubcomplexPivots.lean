import Mathlib

/-! Simultaneous selection of actual boundary columns before and after deleting
a family of rows. The hypotheses concern the integral kernel on the actual
column image, as supplied by the relative homology injection. -/
namespace W112.SubcomplexPivots

variable {E F I J H : Type*} [AddCommGroup E] [AddCommGroup F]
variable [Fintype I] [Fintype J] [Fintype H]

/-- Integer coefficients on the displayed family, with no change of basis. -/
def combination {T : Type*} [Fintype T] (u : T → E) (a : T → ℤ) : E :=
  ∑ i, a i • u i

private theorem map_combination {T : Type*} [Fintype T] (P : E →+ F) (u : T → E) (a : T → ℤ) :
    P (combination u a) = combination (P ∘ u) a := by
  simp only [combination, map_sum, map_zsmul, Function.comp_apply]

private theorem kernel_combination (P : E →+ F) (u : I → E)
    (zero : ∀ i, P (u i) = 0) (a : I → ℤ) : P (combination u a) = 0 := by
  rw [map_combination]
  simp only [combination, Function.comp_apply, zero, smul_zero, Finset.sum_const_zero]

/-- The old selected columns together with actual lifts of the selected quotient
columns give unique integral coordinates on every originally representable target. -/
theorem lift_selected_basis (P : E →+ F) (u : I → E) (v : J → E) (k : H ↪ J)
    (inKernel : ∀ i, P (u i) = 0)
    (oldIndependent : Function.Injective (combination u))
    (downIndependent : Function.Injective (combination (P ∘ v ∘ k)))
    (downSpans : ∀ b : J → ℤ, ∃ y : H → ℤ,
      combination (P ∘ v ∘ k) y = P (combination v b))
    (kernelSpans : ∀ b : J → ℤ, ∀ y : H → ℤ,
      P (combination v b - combination (v ∘ k) y) = 0 →
      ∃ a : I → ℤ, combination u a = combination v b - combination (v ∘ k) y)
    (b : J → ℤ) :
    ∃! ab : (I → ℤ) × (H → ℤ),
      combination u ab.1 + combination (v ∘ k) ab.2 = combination v b := by
  obtain ⟨y, hy⟩ := downSpans b
  have down : P (combination (v ∘ k) y) = P (combination v b) := by
    rw [map_combination P (v ∘ k) y]
    exact hy
  obtain ⟨a, ha⟩ := kernelSpans b y (by rw [map_sub, down, sub_self])
  refine ⟨(a,y), ?_, ?_⟩
  · change combination u a + combination (v ∘ k) y = combination v b
    rw [ha, sub_add_cancel]
  · rintro ⟨a', y'⟩ h
    change combination u a' + combination (v ∘ k) y' = combination v b at h
    have hp := congrArg P h
    rw [map_add, kernel_combination P u inKernel a', zero_add, map_combination P (v ∘ k) y'] at hp
    have same : y' = y := downIndependent (hp.trans hy.symm)
    subst y'
    have sameOld : a' = a := oldIndependent ((eq_sub_iff_add_eq.mpr h).trans ha.symm)
    exact Prod.ext sameOld rfl

end W112.SubcomplexPivots
