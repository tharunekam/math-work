import Mathlib

namespace W68Erdos552.Spectral

/-- Applying the adjacency-square identity on a simultaneous eigenspace
determines the square of its adjacency eigenvalue. -/
theorem eigenvectorSquare {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A L J : V →ₗ[ℝ] V) (x : V) (hx : x ≠ 0) {k η θ : ℝ}
    (identity : A (A x) = (k-1) • x + J x - L x) (sum_zero : J x = 0)
    (leave : L x = η • x) (adjacency : A x = θ • x) : θ ^ 2 = k - 1 - η := by
  have eval : (θ^2) • x = (k-1-η) • x := by
    calc
      (θ^2) • x = θ • (θ • x) := by rw [pow_two, mul_smul]
      _ = A (A x) := by rw [adjacency, map_smul, adjacency]
      _ = (k-1-η) • x := by rw [identity, sum_zero, add_zero, leave, sub_smul (k-1) η]
  have vanishes : (θ^2-(k-1-η)) • x = 0 := by rw [sub_smul, eval, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp vanishes).resolve_right hx)

/-- A commuting adjacency operator preserves any one-dimensional leave
eigenspace, so the leave eigenvalue yields an actual scalar square. -/
theorem simpleLeaveSquare {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A L J : V →ₗ[ℝ] V) (x : V) (hx : x ≠ 0) {k η : ℝ}
    (identity : A (A x) = (k-1) • x + J x - L x) (sum_zero : J x = 0)
    (leave : L x = η • x) (comm : L (A x) = A (L x))
    (line : ∀ y, L y = η • y → ∃ θ : ℝ, y = θ • x) :
    ∃ θ : ℝ, A x = θ • x ∧ θ^2 = k-1-η := by
  have preserves : L (A x) = η • A x := by rw [comm, leave, map_smul]
  obtain ⟨θ, adjacency⟩ := line (A x) preserves
  exact ⟨θ, adjacency, eigenvectorSquare A L J x hx identity sum_zero leave adjacency⟩

/-- A determinant equation in odd dimension forces a square over the same field. -/
theorem oddDeterminantSquare {K : Type*} [Field K] (d δ : K) (h : ℕ)
    (determinants : d ^ 2 = δ ^ (2*h+1)) : ∃ t : K, δ = t ^ 2 := by
  by_cases zero : δ = 0
  · exact ⟨0, by simp [zero]⟩
  refine ⟨d / δ^h, ?_⟩
  rw [div_pow, determinants, pow_add, pow_one, Nat.mul_comm 2 h, pow_mul]
  field_simp <;> ring

end W68Erdos552.Spectral
