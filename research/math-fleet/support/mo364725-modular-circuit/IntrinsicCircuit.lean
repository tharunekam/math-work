import Mathlib

/-! Intrinsic coefficient tests for a circuit presentation. Independent of
ambient saturation and of the physical determinant census. The hypotheses
state the integer Bezout certificate and the rational-line condition in
cross-product form. This is a separate candidate module, not the already
queued ModularCircuit.lean source. -/

namespace W112.IntrinsicCircuit

/-- Cross-product proportionality to a primitive integer vector implies
integer proportionality, without choosing a nonzero coordinate or dividing. -/
theorem integer_multiple_of_cross {C : Type*} [Fintype C]
    (a w x : C → ℤ) (hbez : ∑ j, w j * a j = 1)
    (hcross : ∀ i j, x i * a j = a i * x j) :
    ∃ z : ℤ, ∀ i, x i = z * a i := by
  refine ⟨∑ j, w j * x j, ?_⟩
  intro i
  calc
    x i = x i * (∑ j, w j * a j) := by rw [hbez, mul_one]
    _ = ∑ j, w j * (x i * a j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, w j * (a i * x j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hcross i j]
    _ = (∑ j, w j * x j) * a i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- An integral presentation whose kernel is rationally confined to one
primitive line has kernel precisely the integer multiples of that vector.
No assertion is made about the ambient range being saturated. -/
theorem kernel_multiple_iff {C L : Type*} [Fintype C]
    [AddCommGroup L] [Module ℤ L] (T : (C → ℤ) →ₗ[ℤ] L)
    (a w : C → ℤ) (hbez : ∑ j, w j * a j = 1)
    (ha : T a = 0)
    (hcross : ∀ x : C → ℤ, T x = 0 →
      ∀ i j, x i * a j = a i * x j) (x : C → ℤ) :
    T x = 0 ↔ ∃ z : ℤ, x = z • a := by
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := integer_multiple_of_cross a w x hbez (hcross x hx)
    refine ⟨z, ?_⟩
    funext i
    simpa only [Pi.smul_apply, zsmul_eq_mul] using hz i
  · rintro ⟨z, rfl⟩
    rw [map_smul, ha, smul_zero]

/-- The class of a presented vector can be represented using only coordinates
outside D exactly when its projection onto D is one integer multiple of the
projected primitive relation. This is an explicit quotient test for arbitrary
deletions, not just a single deleted column. -/
theorem represented_off_iff {C L : Type*}
    [AddCommGroup L] [Module ℤ L] (T : (C → ℤ) →ₗ[ℤ] L)
    (a x : C → ℤ) (D : Set C) (ha : T a = 0)
    (hker : ∀ v : C → ℤ, T v = 0 → ∃ z : ℤ, v = z • a) :
    (∃ y : C → ℤ, T y = T x ∧ ∀ j ∈ D, y j = 0) ↔
      ∃ z : ℤ, ∀ j ∈ D, x j = z * a j := by
  constructor
  · rintro ⟨y, hy, hD⟩
    have hk : T (x - y) = 0 := by rw [map_sub, hy, sub_self]
    obtain ⟨z, hz⟩ := hker (x - y) hk
    refine ⟨z, ?_⟩
    intro j hj
    have hj' : x j - y j = z * a j := by
      simpa only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul] using congrFun hz j
    rwa [hD j hj, sub_zero] at hj'
  · rintro ⟨z, hz⟩
    refine ⟨x - z • a, ?_, ?_⟩
    · rw [map_sub, map_smul, ha, smul_zero, sub_zero]
    · intro j hj
      simp only [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
      exact sub_eq_zero.mpr (hz j hj)

/-- Single-deletion membership in the intrinsic column lattice is exactly
divisibility by the corresponding primitive coefficient. -/
theorem represented_off_single_iff {C L : Type*}
    [AddCommGroup L] [Module ℤ L] (T : (C → ℤ) →ₗ[ℤ] L)
    (a x : C → ℤ) (i : C) (ha : T a = 0)
    (hker : ∀ v : C → ℤ, T v = 0 → ∃ z : ℤ, v = z • a) :
    (∃ y : C → ℤ, T y = T x ∧ y i = 0) ↔ a i ∣ x i := by
  rw [show (∃ y : C → ℤ, T y = T x ∧ y i = 0) ↔
      (∃ y : C → ℤ, T y = T x ∧ ∀ j ∈ ({i} : Set C), y j = 0) from by
        simp]
  rw [represented_off_iff T a x ({i} : Set C) ha hker]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, (hz i (Set.mem_singleton i)).trans (mul_comm z (a i))⟩
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    intro j hj
    have hji : j = i := Set.mem_singleton_iff.mp hj
    subst j
    exact hz.trans (mul_comm (a i) z)

end W112.IntrinsicCircuit
