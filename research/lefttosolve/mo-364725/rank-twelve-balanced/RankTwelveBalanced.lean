import Mathlib

namespace MO364725.Resume.RankTwelveBalanced

theorem compressed_kernel_exact {K R C T : Type*} [Field K]
    [Fintype C] [Fintype T]
    (A : Matrix R C K) (G : Matrix C T K) (a : C → K) (b : T → K)
    (hG : Function.Injective G.mulVec) (hab : G.mulVec b = a)
    (hker : ∀ y, A.mulVec y = 0 ↔ ∃ t : K, y = t • a)
    (x : T → K) :
    (A * G).mulVec x = 0 ↔ ∃ t : K, x = t • b := by
  rw [← Matrix.mulVec_mulVec, hker]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, hG ?_⟩
    rw [Matrix.mulVec_smul, hab]
    exact ht
  · rintro ⟨t, rfl⟩
    exact ⟨t, by rw [Matrix.mulVec_smul, hab]⟩

theorem compression_injective_of_section {K C T : Type*} [Field K]
    [Fintype C] [Fintype T] [DecidableEq T]
    (G : Matrix C T K) (H : Matrix T C K) (h : H * G = 1) :
    Function.Injective G.mulVec := by
  intro x y hxy
  have he := congrArg H.mulVec hxy
  simpa only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] using he

theorem single_hit_forbidden {K R C : Type*} [Field K] [Fintype C]
    (A : Matrix R C K) (a : C → K) (hrel : A.mulVec a = 0)
    (i : R) (j : C) (hj : a j ≠ 0)
    (h : ∀ k, k ≠ j → A i k = 0 ∨ a k = 0) : A i j = 0 := by
  classical
  have hs : ∑ k, A i k * a k = 0 := by
    simpa only [Matrix.mulVec_apply_eq_sum, Pi.zero_apply] using congrFun hrel i
  have he : ∑ k, A i k * a k = A i j * a j := by
    apply Finset.sum_eq_single j
    · intro k _ hk
      rcases h k hk with hz | hz
      · simp [hz]
      · simp [hz]
    · simp
  rw [he] at hs
  exact (mul_eq_zero.mp hs).resolve_right hj

theorem captured_support_zero_other_rows {K R C : Type*} [Field K] [Fintype C]
    (A : Matrix R C K) (a : C → K) (hrel : A.mulVec a = 0)
    (r : R) (captured : ∀ j, a j ≠ 0 → A r j ≠ 0)
    (pair : ∀ i, i ≠ r → ∀ j k, j ≠ k → A r j ≠ 0 → A r k ≠ 0 →
      A i j ≠ 0 → A i k = 0)
    (i : R) (hi : i ≠ r) (j : C) (hj : a j ≠ 0) : A i j = 0 := by
  by_contra hn
  apply hn
  apply single_hit_forbidden A a hrel i j hj
  intro k hk
  by_cases ha : a k = 0
  · exact Or.inr ha
  · exact Or.inl (pair i hi j k (Ne.symm hk) (captured j hj) (captured k ha) hn)

theorem captured_support_kernel {K R C : Type*} [Field K] [Fintype C]
    (A : Matrix R C K) (a b : C → K) (hrel : A.mulVec a = 0)
    (r : R) (captured : ∀ j, a j ≠ 0 → A r j ≠ 0)
    (pair : ∀ i, i ≠ r → ∀ j k, j ≠ k → A r j ≠ 0 → A r k ≠ 0 →
      A i j ≠ 0 → A i k = 0)
    (hs : ∀ j, a j = 0 → b j = 0)
    (hr : ∑ j, A r j * b j = 0) : A.mulVec b = 0 := by
  classical
  funext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.zero_apply]
  by_cases hi : i = r
  · simpa [hi] using hr
  · apply Finset.sum_eq_zero
    intro j _
    by_cases hj : a j = 0
    · simp [hs j hj]
    · simp [captured_support_zero_other_rows A a hrel r captured pair i hi j hj]

end MO364725.Resume.RankTwelveBalanced
