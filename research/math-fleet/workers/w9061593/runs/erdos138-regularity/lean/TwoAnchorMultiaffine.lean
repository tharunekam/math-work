import AffineBoxFrequencyFaces

namespace E138Regularity.Higher
open Classical

/-- Coefficientwise linear combinations preserve the recursive multiaffine representation. -/
def axisCombine {K : Type*} [CommRing K] (a b : K) :
    (n : ℕ) → AxisPolynomial K n → AxisPolynomial K n → AxisPolynomial K n
  | 0, P, Q => a*P+b*Q
  | n+1, P, Q => (axisCombine a b n P.1 Q.1, axisCombine a b n P.2 Q.2)

theorem axisCombine_eval {K : Type*} [CommRing K] (a b : K) (n : ℕ)
    (P Q : AxisPolynomial K n) (w : Fin n → K) :
    axisPolynomialValue n (axisCombine a b n P Q) w =
      a*axisPolynomialValue n P w + b*axisPolynomialValue n Q w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [axisCombine, axisPolynomialValue, ih]
    ring

/-- The coefficient tensor of the affine interpolation between two lower-dimensional models. -/
noncomputable def joinAxis {K : Type*} [Field K] (s t : K) (n : ℕ)
    (P Q : AxisPolynomial K n) : AxisPolynomial K (n+1) :=
  (axisCombine (-(t-s)⁻¹) ((t-s)⁻¹) n P Q,
   axisCombine (t*(t-s)⁻¹) (-s*(t-s)⁻¹) n P Q)

theorem joinAxis_eval {K : Type*} [Field K] (s t x : K) (n : ℕ)
    (P Q : AxisPolynomial K n) (w : Fin n → K) :
    axisPolynomialValue (n+1) (joinAxis s t n P Q) (Fin.cons x w) =
      ((t-x)*axisPolynomialValue n P w + (x-s)*axisPolynomialValue n Q w)/(t-s) := by
  simp only [joinAxis, axisPolynomialValue, Fin.cons_zero, Fin.tail_cons, axisCombine_eval, div_eq_mul_inv]
  ring

/-- One pair of anchors reconstructs every retained point in each successful context.
The two input functions share those contexts and may model components of a vector simultaneously. -/
theorem join_two_anchored_models {K : Type*} [Field K] (n : ℕ)
    (s t : K) (distinct : s ≠ t) (P Q : AxisPolynomial K n)
    (C : Set (Fin n → K)) (S : (Fin n → K) → Set K)
    (φ : K → (Fin n → K) → K)
    (left_mem : ∀ w∈C, s ∈ S w) (right_mem : ∀ w∈C, t ∈ S w)
    (left_agree : ∀ w∈C, axisPolynomialValue n P w = φ s w)
    (right_agree : ∀ w∈C, axisPolynomialValue n Q w = φ t w)
    (line : ∀ w∈C, ∃ a b : K, ∀ x∈S w, φ x w = a*x+b) :
    ∀ w∈C, ∀ x∈S w, axisPolynomialValue (n+1) (joinAxis s t n P Q) (Fin.cons x w) = φ x w := by
  intro w hw x hx
  obtain ⟨a, b, h⟩ := line w hw
  rw [joinAxis_eval, left_agree w hw, right_agree w hw,
    h s (left_mem w hw), h t (right_mem w hw), h x hx]
  field_simp [sub_ne_zero.mpr distinct.symm] <;> ring

/-- A singleton slice gives a multiaffine extension constant in the new coordinate. -/
def fixedAxis {K : Type*} [CommRing K] (n : ℕ) (P : AxisPolynomial K n) :
    AxisPolynomial K (n+1) := (axisCombine 0 0 n P P,P)

theorem fixedAxis_eval {K : Type*} [CommRing K] (n : ℕ) (P : AxisPolynomial K n)
    (w : Fin n → K) (x : K) :
    axisPolynomialValue (n+1) (fixedAxis n P) (Fin.cons x w) = axisPolynomialValue n P w := by
  simp [fixedAxis, axisPolynomialValue, axisCombine_eval]

end E138Regularity.Higher
