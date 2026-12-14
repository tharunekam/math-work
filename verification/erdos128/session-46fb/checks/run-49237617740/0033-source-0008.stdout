import E128Session1a4f.Compact.Half
import E128Session1a4f.CompactSelection

set_option autoImplicit false

namespace E128Session1a4f.Compact

open scoped BigOperators

structure ProductTerm (r : ℕ) where
  left : Fin (14+r)
  right : Fin (14+r)
  weight : ℕ

structure SquareTerm where
  normal : IVec
  weight : ℕ

structure HalfTerm (r : ℕ) where
  half : Half
  weight : ℕ
  low : Dual r
  high : Dual r

structure Leaf (r : ℕ) where
  den : ℕ
  productCount : ℕ
  products : Fin productCount → ProductTerm r
  squareCount : ℕ
  squares : Fin squareCount → SquareTerm
  halfCount : ℕ
  halves : Fin halfCount → HalfTerm r

/-- Scale40 gives the integer full-matrix residual. Its diagonal entries are
twice the ordinary monomial coefficients, while off-diagonal entries are the
ordinary combined coefficients. A square normal is never a system row. -/
def residual {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) : IMat := fun i j =>
  3200 * (d.den : ℤ) -
    25 * (∑ t, ((d.products t).weight : ℤ) *
      symProd (facet s (d.products t).left) (facet s (d.products t).right) i j) -
    40000 * (∑ t, ((d.squares t).weight : ℤ) *
      symProd (d.squares t).normal (d.squares t).normal i j) -
    40000 * (∑ t, ((d.halves t).weight : ℤ) * energy2 g (d.halves t).half i j)

def CheckLeaf {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) : Prop :=
  0 < d.den ∧ 0 < d.halfCount ∧ (∑ t, (d.halves t).weight) = d.den ∧
    (∀ t, 0 < (d.halves t).weight ∧
      CheckHalf s (d.halves t).half (d.halves t).low (d.halves t).high) ∧
    (∀ i j, 0 ≤ residual s g d i j)

instance {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) :
    Decidable (CheckLeaf s g d) := by
  unfold CheckLeaf
  infer_instance

def productTotal {r : ℕ} (s : LinearSystem r) (d : Leaf r) (w : W) : ℝ :=
  ∑ t, ((d.products t).weight : ℝ) *
    (lin (facet s (d.products t).left) w * lin (facet s (d.products t).right) w)

def squareTotal {r : ℕ} (d : Leaf r) (w : W) : ℝ :=
  ∑ t, ((d.squares t).weight : ℝ) *
    (lin (d.squares t).normal w * lin (d.squares t).normal w)

noncomputable def halfTotal {r : ℕ} (g : Graph) (d : Leaf r) (w : W) : ℝ :=
  ∑ t, ((d.halves t).weight : ℝ) * energy g (takeHalf (d.halves t).half w)

theorem weighted_twice {k : ℕ} (a b : Fin k → ℝ) :
    (∑ t, a t * (2 * b t)) = 2 * ∑ t, a t * b t := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem residual_identity {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r) (w : W) :
    quad (residual s g d) w = 3200 * (d.den : ℝ) * (mass w)^2 -
      50 * productTotal s d w - 80000 * squareTotal d w - 80000 * halfTotal g d w := by
  unfold residual
  simp only [quad_sub, quad_const, quad_smul, quad_weighted,
    quad_symProd, quad_energy2]
  push_cast
  simp only [mul_assoc]
  rw [weighted_twice, weighted_twice, weighted_twice]
  unfold productTotal squareTotal halfTotal
  ring

theorem productTotal_nonneg {r : ℕ} (s : LinearSystem r) (d : Leaf r)
    (w : W) (hw : ∀ i, 0 ≤ w i) (hs : s.Holds w) : 0 ≤ productTotal s d w := by
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (by positivity)
    (mul_nonneg (facet_nonneg s (d.products t).left w hw hs)
      (facet_nonneg s (d.products t).right w hw hs))

theorem squareTotal_nonneg {r : ℕ} (d : Leaf r) (w : W) : 0 ≤ squareTotal d w := by
  apply Finset.sum_nonneg
  intro t _
  exact mul_nonneg (by positivity) (mul_self_nonneg (lin (d.squares t).normal w))

theorem positive_mixture_choice {k : ℕ} (weights : Fin k → ℕ) (values : Fin k → ℝ)
    (den : ℕ) (bound : ℝ) (hk : 0 < k) (hp : ∀ i, 0 < weights i)
    (hsum : (∑ i, weights i) = den)
    (hbound : (∑ i, (weights i : ℝ) * values i) ≤ (den : ℝ) * bound) :
    ∃ i, values i ≤ bound := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hsumReal : (∑ i, (weights i : ℝ)) = (den : ℝ) := by exact_mod_cast hsum
  apply E128Session1a4f.CompactSelection.exists_le_of_positive_weighted_sum
    (fun i : Fin k => (weights i : ℝ)) values bound
  · intro i
    exact_mod_cast hp i
  · rw [hsumReal, mul_comm bound]
    exact hbound

/-- The only certificate-specific proof input is a closed, decidable integer
check. All statements about real weights follow from these generic lemmas. -/
theorem leaf_sound {r : ℕ} (s : LinearSystem r) (g : Graph) (d : Leaf r)
    (hc : CheckLeaf s g d) (w : W) (hw : ∀ i, 0 ≤ w i) (hs : s.Holds w) : Good g w := by
  rcases hc with ⟨_hden, hcount, hsum, hhalves, hresidual⟩
  have hq : 0 ≤ quad (residual s g d) w := quad_nonneg _ _ hresidual hw
  rw [residual_identity] at hq
  have hp := productTotal_nonneg s d w hw hs
  have hsq := squareTotal_nonneg d w
  have hbound : halfTotal g d w ≤ (d.den : ℝ) * ((mass w)^2 / 25) := by
    nlinarith only [hq, hp, hsq]
  obtain ⟨k, hk⟩ := positive_mixture_choice (fun t => (d.halves t).weight)
    (fun t => energy g (takeHalf (d.halves t).half w)) d.den ((mass w)^2 / 25)
    hcount (fun t => (hhalves t).1) hsum hbound
  refine ⟨takeHalf (d.halves k).half w, ?_, takeHalf_mass _ _, hk⟩
  exact takeHalf_capacity s _ _ _ (hhalves k).2 w hw hs

end E128Session1a4f.Compact

-- Dimension-14 adaptation by sess-20261214-0603-1a4f.
-- Original compact semantics: sess-20261211-2255-82f0; original donor framework W9061604/W160/W17.
