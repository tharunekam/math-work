import Mathlib

namespace Erdos552

/-- Minimum possible dimension of a nondegenerate F5 form with the specified
dimension parity and determinant square class. -/
def wittCapacityMin (parity discr : ℕ) : ℕ :=
  if parity % 2 = 1 then 1 else if discr % 2 = 1 then 2 else 0

theorem wittCapacityMin_le (o parity discr : ℕ)
    (hp : o % 2 = parity % 2)
    (hd : discr % 2 = 1 → o ≠ 0) :
    wittCapacityMin parity discr ≤ o := by
  by_cases h : parity % 2 = 1
  · simp [wittCapacityMin, h]
    omega
  · by_cases h' : discr % 2 = 1
    · simp [wittCapacityMin, h, h']
      have ho := hd h'
      omega
    · simp [wittCapacityMin, h, h']

theorem wittCapacityMin_parity (parity discr : ℕ) :
    wittCapacityMin parity discr % 2 = parity % 2 := by
  by_cases h : parity % 2 = 1
  · simp [wittCapacityMin, h]
  · by_cases h' : discr % 2 = 1
    · simp [wittCapacityMin, h, h']
      omega
    · simp [wittCapacityMin, h, h']
      omega

/-- Two adjacent odd-root chain budgets must fit the same primitive space. -/
theorem witt_adjacent_capacity (b e o o' p p' d d' : ℕ)
    (hb : b = 2 * e + o + o')
    (hp : o % 2 = p % 2) (hp' : o' % 2 = p' % 2)
    (hd : d % 2 = 1 → o ≠ 0) (hd' : d' % 2 = 1 → o' ≠ 0) :
    wittCapacityMin p d + wittCapacityMin p' d' ≤ b := by
  have h := wittCapacityMin_le o p d hp hd
  have h' := wittCapacityMin_le o' p' d' hp' hd'
  omega

/-- Conversely the minimal two budgets leave a nonnegative even remainder. -/
theorem witt_adjacent_remainder (b p p' d d' : ℕ)
    (hb : wittCapacityMin p d + wittCapacityMin p' d' ≤ b)
    (hp : b % 2 = (p + p') % 2) :
    ∃ e : ℕ, b = 2 * e + wittCapacityMin p d + wittCapacityMin p' d' := by
  have h := wittCapacityMin_parity p d
  have h' := wittCapacityMin_parity p' d'
  refine ⟨(b - (wittCapacityMin p d + wittCapacityMin p' d')) / 2, ?_⟩
  omega

/-- No internal gap is needed for a capacity contradiction. -/
theorem witt_two_adjacent_anisotropic_impossible (e o o' : ℕ)
    (hb : 2 = 2 * e + o + o')
    (hp : o % 2 = 0) (hp' : o' % 2 = 0)
    (ho : o ≠ 0) (ho' : o' ≠ 0) : False := by
  omega

/-- Over F5 every nonsingular diagonal plane admits a self-adjoint
square root of either nonzero nonsquare scalar. The scalar equations
are those of the trace-zero matrix with rows (x,y), (z,-x). -/
theorem witt_five_nonsquare_plane :
    ∀ a b lam : ZMod 5, a ≠ 0 → b ≠ 0 → (lam = 2 ∨ lam = 3) →
      ∃ x y z : ZMod 5, a * y = b * z ∧ x * x + y * z = lam := by
  decide

end Erdos552

#print axioms Erdos552.wittCapacityMin_le
#print axioms Erdos552.wittCapacityMin_parity
#print axioms Erdos552.witt_adjacent_capacity
#print axioms Erdos552.witt_adjacent_remainder
#print axioms Erdos552.witt_two_adjacent_anisotropic_impossible
#print axioms Erdos552.witt_five_nonsquare_plane
