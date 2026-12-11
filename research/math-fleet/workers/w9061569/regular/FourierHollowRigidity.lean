import Mathlib

namespace Erdos552

/-- Distinct spectral values force a commuting matrix coefficient to vanish. -/
theorem fourier_commuting_coefficient {F : Type*} [Field F]
    (a b x : F) (hne : a ≠ b) (h : a * x = b * x) : x = 0 := by
  have hz : (a - b) * x = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

/-- A zero diagonal Fourier expansion cannot have any nonzero coefficient
when the frequencies have dual coordinate functionals. -/
theorem fourier_hollow_coefficient {F ι α : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] (chi : ι → (α → F))
    (L : ι → (α → F) →ₗ[F] F) (c : ι → F)
    (hL : ∀ i j, L i (chi j) = if j = i then 1 else 0)
    (hz : ∑ i, c i • chi i = 0) (j : ι) : c j = 0 := by
  have h := congrArg (L j) hz
  simpa [map_sum, map_smul, hL, smul_eq_mul, mul_ite] using h

/-- Reflection converts a circulant Gram factor to a square root. -/
theorem fourier_reflection_square {R : Type*} [Ring R]
    (M Q N : R) (h : Q * M * Q = N) :
    (M * Q)^2 = M * N := by
  calc
    (M * Q)^2 = M * (Q * M * Q) := by noncomm_ring
    _ = M * N := by rw [h]

/-- An involutory reflection intertwines the two transposed factors. -/
theorem fourier_reflection_intertwine {R : Type*} [Ring R]
    (M Q N : R) (hQ : Q * Q = 1) (h : Q * M * Q = N) :
    Q * N = M * Q := by
  rw [← h]
  calc
    Q * (Q * M * Q) = (Q * Q) * M * Q := by noncomm_ring
    _ = M * Q := by rw [hQ, one_mul]

/-- If the norm of a field element is nonsquare in the fixed field,
a fixed-field scalar square root is impossible. -/
theorem fourier_norm_square_exclusion {F : Type*} [Field F]
    (f r : F) (e h : ℕ) (hbad : f^(e*h) ≠ 1)
    (hr : r^2 = f^e) (hu : r^(2*h) = 1) : False := by
  apply hbad
  rw [pow_mul, ← hr, ← pow_mul, hu]

/-- The fourth vertex of the additive four-cycle is distinct from each
of its three other vertices. -/
theorem fourier_additive_four_cycle {G : Type*} [AddCommGroup G]
    (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hs : a + b ≠ 0) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a+b ≠ 0 ∧ a+b ≠ a ∧ a+b ≠ b := by
  refine ⟨ha, hb, hab, hs, ?_, ?_⟩
  · intro h
    apply hb
    exact add_left_cancel (h.trans (add_zero a).symm)
  · intro h
    apply ha
    exact add_right_cancel (h.trans (zero_add b).symm)

/-- The elementary multiplicative-support budget used with the Fourier
uncertainty estimate. -/
theorem fourier_sparse_collision_exclusion (n d m s t : ℕ)
    (hn : n ≤ s*t) (hs : s ≤ 2*d) (ht : t ≤ m*m)
    (hsmall : 2*d*(m*m) < n) : False := by
  have hle : s*t ≤ (2*d)*(m*m) := Nat.mul_le_mul hs ht
  omega

end Erdos552

#print axioms Erdos552.fourier_commuting_coefficient
#print axioms Erdos552.fourier_hollow_coefficient
#print axioms Erdos552.fourier_reflection_square
#print axioms Erdos552.fourier_reflection_intertwine
#print axioms Erdos552.fourier_norm_square_exclusion
#print axioms Erdos552.fourier_additive_four_cycle
#print axioms Erdos552.fourier_sparse_collision_exclusion
