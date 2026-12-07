prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver

namespace Erdos101.GridCoordinates

open Lean.Grind

universe u

private theorem cancel_left_nonzero {K : Type u} [Field K] {s x y : K}
    (hs : s ≠ 0) (h : s * x = s * y) : x = y := by
  have hi := Field.inv_mul_cancel hs
  calc
    x = ((Inv.inv s) * s) * x := by rw [hi, Semiring.one_mul]
    _ = (Inv.inv s) * (s * x) := Semiring.mul_assoc _ _ _
    _ = (Inv.inv s) * (s * y) := congrArg ((Inv.inv s) * ·) h
    _ = ((Inv.inv s) * s) * y := (Semiring.mul_assoc _ _ _).symm
    _ = y := by rw [hi, Semiring.one_mul]

/-- Normalize the two adjacent row intercepts to A₀=(1,0), B₀=(0,1).
Write Aⱼ=(aⱼ,0), Bⱼ=(0,bⱼ), and q=a₂. The six hypotheses
are the two equal-direction determinants at each of the three interior
columns. They force the same two-index dilation on both parities. -/
theorem five_intercept_transport {K : Type u} [Field K]
    (a₁ q a₃ a₄ b₁ b₂ b₃ b₄ : K) (ha₁ : a₁ ≠ 0) (hb₃ : b₃ ≠ 0)
    (h1forward : a₁ * b₂ = b₁) (h1back : b₁ * q = a₁)
    (h2forward : q * b₃ = b₂ * a₁) (h2back : b₂ * a₃ = q * b₁)
    (h3forward : a₃ * b₄ = b₃ * q) (h3back : b₃ * a₄ = a₃ * b₂) :
    q * b₂ = 1 ∧ a₃ = q * a₁ ∧ q * b₃ = b₁ ∧
    a₄ = q * q ∧ q * b₄ = b₂ := by
  have h₂ : q * b₂ = 1 := cancel_left_nonzero ha₁ (by
    calc
      a₁ * (q * b₂) = (a₁ * b₂) * q := by
        rw [CommSemiring.mul_comm q b₂, Semiring.mul_assoc]
      _ = b₁ * q := congrArg (· * q) h1forward
      _ = a₁ := h1back
      _ = a₁ * 1 := (Semiring.mul_one _).symm)
  have h₃x : a₃ = q * a₁ := by
    calc
      a₃ = (q * b₂) * a₃ := by rw [h₂, Semiring.one_mul]
      _ = q * (b₂ * a₃) := Semiring.mul_assoc _ _ _
      _ = q * (q * b₁) := congrArg (q * ·) h2back
      _ = q * a₁ := by rw [CommSemiring.mul_comm q b₁, h1back]
  have h₃y : q * b₃ = b₁ := h2forward.trans ((CommSemiring.mul_comm b₂ a₁).trans h1forward)
  have h₄x : a₄ = q * q := cancel_left_nonzero hb₃ (by
    calc
      b₃ * a₄ = a₃ * b₂ := h3back
      _ = (q * b₂) * a₁ := by
        rw [h₃x, Semiring.mul_assoc, CommSemiring.mul_comm a₁ b₂, Semiring.mul_assoc]
      _ = a₁ := by rw [h₂, Semiring.one_mul]
      _ = b₁ * q := h1back.symm
      _ = (q * b₃) * q := congrArg (· * q) h₃y.symm
      _ = b₃ * (q * q) := by rw [CommSemiring.mul_comm q b₃, Semiring.mul_assoc])
  have h₄y : q * b₄ = b₂ := cancel_left_nonzero ha₁ (by
    calc
      a₁ * (q * b₄) = a₃ * b₄ := by
        rw [h₃x, ← Semiring.mul_assoc, CommSemiring.mul_comm a₁ q]
      _ = b₃ * q := h3forward
      _ = b₁ := (CommSemiring.mul_comm b₃ q).trans h₃y
      _ = a₁ * b₂ := h1forward.symm)
  exact ⟨h₂, h₃x, h₃y, h₄x, h₄y⟩

/-- If two finite adjacent rows are parallel, put them at heights 0 and 1.
Equality of column and diagonal directions then gives additive two-index
transport. This statement holds in any commutative ring. -/
theorem five_intercept_translation {K : Type u} [CommRing K]
    (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : K)
    (h1forward : b₂ - a₀ = b₁ - a₁) (h1back : b₀ - a₂ = b₁ - a₁)
    (h2forward : b₃ - a₁ = b₂ - a₂) (h2back : b₁ - a₃ = b₂ - a₂)
    (h3forward : b₄ - a₂ = b₃ - a₃) (h3back : b₂ - a₄ = b₃ - a₃) :
    let d := a₂ - a₀
    a₃ = a₁ + d ∧ a₄ = a₂ + d ∧
    b₂ = b₀ - d ∧ b₃ = b₁ - d ∧ b₄ = b₂ - d := by
  dsimp
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

/-- The diagonal linear map (x,y) ↦ (qx,ry) transports every affine
line equation. This covers columns and the translated lines parallel to them. -/
theorem transport_affine_line {K : Type u} [CommRing K] (q r a b c x y : K)
    (h : b * x + a * y = c) :
    (r * b) * (q * x) + (q * a) * (r * y) = (q * r) * c := by
  calc
    _ = (q * r) * (b * x + a * y) := by grind
    _ = _ := congrArg ((q * r) * ·) h

#print axioms transport_affine_line
#print axioms five_intercept_transport
#print axioms five_intercept_translation

end Erdos101.GridCoordinates
