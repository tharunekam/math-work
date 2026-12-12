import Mathlib

namespace W57.JointProjection

/-- A single combined coarse moment suffices, even if its individual
family terms do not vanish. -/
theorem joint_coarse_cancel {κ ι : Type*} (F : Finset κ) (S : κ → Finset ι)
    (a p q : κ → ι → ℝ) (p0 q0 : κ → ℝ) (c : ℝ)
    (h : ∑ f ∈ F, (q0 f-c*p0 f)*(∑ j ∈ S f, a f j) = 0) :
    (∑ f ∈ F, ∑ j ∈ S f, a f j*(q f j-c*p f j)) =
      ∑ f ∈ F, ∑ j ∈ S f, a f j*((q f j-q0 f)-c*(p f j-p0 f)) := by
  calc
    _ = (∑ f ∈ F, ∑ j ∈ S f, a f j*((q f j-q0 f)-c*(p f j-p0 f))) +
        (∑ f ∈ F, (q0 f-c*p0 f)*(∑ j ∈ S f, a f j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [h, add_zero]

/-- The original-terminal slot range strictly contains the amplitude range
when the latter has a trivial nonpositive/equality cone and the former
contains a nonzero vector of the contracting sign. -/
theorem strict_slot_range {A X ι κ : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup X] [Module ℝ X]
    (T : A →ₗ[ℝ] X) (F : X →ₗ[ℝ] ((ι → ℝ) × (κ → ℝ)))
    (hcone : ∀ a : A, (∀ i, (F (T a)).1 i ≤ 0) →
      (∀ j, (F (T a)).2 j = 0) → a = 0)
    (z : X) (hzneg : ∀ i, (F z).1 i ≤ 0)
    (hzzero : ∀ j, (F z).2 j = 0) (hnz : F z ≠ 0) :
    Function.Injective (F.comp T) ∧ LinearMap.range (F.comp T) < LinearMap.range F := by
  have hzero (a : A) (ha : F (T a) = 0) : a = 0 := by
    apply hcone a
    · intro i
      simp [ha]
    · intro j
      simp [ha]
  have hinj : Function.Injective (F.comp T) := by
    intro a b hab
    have h : (F.comp T) (a-b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hzero (a-b) h)
  have hle : LinearMap.range (F.comp T) ≤ LinearMap.range F := by
    intro y hy
    rcases hy with ⟨a, rfl⟩
    exact ⟨T a, rfl⟩
  have hnot : F z ∉ LinearMap.range (F.comp T) := by
    rintro ⟨a, ha⟩
    change F (T a) = F z at ha
    have ha0 : a = 0 := hcone a
      (fun i => by rw [ha]; exact hzneg i)
      (fun j => by rw [ha]; exact hzzero j)
    exact hnz (by simpa [ha0] using ha.symm)
  refine ⟨hinj, lt_of_le_of_ne hle ?_⟩
  intro heq
  apply hnot
  rw [heq]
  exact ⟨z, rfl⟩

/-- The strict slot range costs at least one extra dimension. -/
theorem strict_slot_finrank {A X ι κ : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup X] [Module ℝ X]
    [Fintype ι] [Fintype κ]
    (T : A →ₗ[ℝ] X) (F : X →ₗ[ℝ] ((ι → ℝ) × (κ → ℝ)))
    (hcone : ∀ a : A, (∀ i, (F (T a)).1 i ≤ 0) →
      (∀ j, (F (T a)).2 j = 0) → a = 0)
    (z : X) (hzneg : ∀ i, (F z).1 i ≤ 0)
    (hzzero : ∀ j, (F z).2 j = 0) (hnz : F z ≠ 0) :
    Module.finrank ℝ A + 1 ≤ Module.finrank ℝ (LinearMap.range F) := by
  obtain ⟨hi, hl⟩ := strict_slot_range T F hcone z hzneg hzzero hnz
  have h := Submodule.finrank_lt_finrank_of_lt hl
  rw [LinearMap.finrank_range_of_inj hi] at h
  exact h

end W57.JointProjection
