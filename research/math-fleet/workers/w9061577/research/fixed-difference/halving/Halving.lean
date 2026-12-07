import Mathlib

namespace W9061577.Halving

/-- Four times the Jacobian abscissa in the tangent quartic chart, modulo 16.
Odd units have fourth power one in this ring. -/
def scaledAbscissa (j₀ z₀ t₀ q c d j z : ZMod 16) : ZMod 16 :=
  let t := (z-z₀)*(j-j₀)^3
  let u := t-t₀
  let y := 2*(t^3+2)*(j-j₀)+6*j₀+3*z₀*t^2
  (2*q*(y+q)+d*u)*(u^3)^2 + 11*c

def oddResidue (j : ZMod 16) : Prop := j.val % 2 = 1

def forwardCondition (r j z : ZMod 16) : Prop :=
  oddResidue j ∧ oddResidue z ∧ 2*j^3+z^3+(6*r^2-2)*j-z = 210768

instance (r j z : ZMod 16) : Decidable (forwardCondition r j z) := by
  unfold forwardCondition oddResidue
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem three_forward_images : ∀ j z : ZMod 16,
    (forwardCondition 84 j z → scaledAbscissa 12 13 5 7 14 12 j z = 8) ∧
    (forwardCondition 102 j z → scaledAbscissa 2 12 14 12 0 8 j z = 8) ∧
    (forwardCondition 1274 j z → scaledAbscissa 0 7 13 13 14 12 j z = 8) := by
  decide

theorem odd_unit_inverse : ∀ x : ZMod 16, oddResidue x → x*x^3=1 := by
  unfold oddResidue
  decide

/-- After writing x=2u and y=2v, with v odd, the doubling equation forces
the residue of Uv² to be a square modulo 4. -/
theorem no_square_at_twice_odd : ∀ x v : ZMod 4, v.val % 2 = 1 → 2*v^2 ≠ x^2 := by
  decide

def shortA (r : ℤ) : ℤ := 6*(6*r^2-2)
def shortB (r : ℤ) : ℤ := -2*(6*r^2-2)^3-27*210768^2+4

def halfPolynomial (r n d x : ℤ) : ℤ :=
  d*((x^2-shortA r)^2-8*shortB r*x) - 4*n*(x^3+shortA r*x+shortB r)

def halfDerivative (r n d x : ℤ) : ℤ :=
  d*(4*x*(x^2-shortA r)-8*shortB r) - 4*n*(3*x^2+shortA r)

def orderWitness (x : ℤ) (k : ℕ) : Prop := x % (2^(k+1)) = 2^k

theorem hensel_data :
    orderWitness (halfPolynomial 84 50949895317333009691142132 910146038834407746361 22) 11 ∧
    orderWitness (halfDerivative 84 50949895317333009691142132 910146038834407746361 22) 5 ∧
    orderWitness (halfPolynomial 102 1982823023644449554163146450865641 105424943903924632896664900 1) 5 ∧
    orderWitness (halfDerivative 102 1982823023644449554163146450865641 105424943903924632896664900 1) 2 ∧
    orderWitness (halfPolynomial 1274 203745368079266957766083229321047234847868 371675775154419348317039640121569 10) 12 ∧
    orderWitness (halfDerivative 1274 203745368079266957766083229321047234847868 371675775154419348317039640121569 10) 5 := by
  unfold orderWitness halfPolynomial halfDerivative shortA shortB
  decide

def twoDivision {R : Type*} [CommRing R] (r x : R) : R :=
  let A := 6*r^2-2
  x^3+6*A*x-2*A^3-27*210768^2+4

private theorem local_nonroot : ∀ r x : ZMod 8, twoDivision r x ≠ 0 := by decide

theorem two_division_integer_nonroot (r x : ℤ) : twoDivision r x ≠ 0 := by
  intro h
  apply local_nonroot (r : ZMod 8) (x : ZMod 8)
  have hm := congrArg (Int.castRingHom (ZMod 8)) h
  norm_num [twoDivision] at hm ⊢
  exact hm

open Polynomial

theorem two_division_rational_nonroot (r : ℤ) (x : ℚ) :
    twoDivision (r : ℚ) x ≠ 0 := by
  intro h
  let A : ℤ := 6*r^2-2
  let P : Polynomial ℤ := X^3+6*C A*X-2*(C A)^3-27*210768^2+4
  have hm : P.Monic := by dsimp [P]; monicity!
  have he : aeval x P = 0 := by
    norm_num [P, A, twoDivision, map_ofNat] at h ⊢
    exact h
  obtain ⟨x', hx', _⟩ := exists_integer_of_is_root_of_monic hm he
  change x = (x' : ℚ) at hx'
  rw [hx'] at h
  apply two_division_integer_nonroot r x'
  apply (Int.cast_injective (α := ℚ))
  unfold twoDivision at h ⊢
  push_cast
  norm_num at h ⊢
  exact h

def nonsingularMod {R : Type*} [CommRing R] (r : R) : Prop :=
  let A := 6*r^2-2
  4*(6*A)^3+27*(-2*A^3-27*210768^2+4)^2 ≠ 0

def pointCount (p : ℕ) [NeZero p] (r : ZMod p) : ℕ := 1 +
  (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2^2 = twoDivision r xy.1).card

theorem good_five : ∀ r : ZMod 5, nonsingularMod r := by
  unfold nonsingularMod
  decide

theorem good_seven : ∀ r : ZMod 7, nonsingularMod r := by
  unfold nonsingularMod
  decide

theorem five_counts : ∀ r : ZMod 5,
    pointCount 5 r = ([5,3,2,2,3] : List ℕ)[r.val]! := by decide

theorem seven_counts : ∀ r : ZMod 7,
    pointCount 7 r = ([6,4,4,6,6,4,4] : List ℕ)[r.val]! := by decide

end W9061577.Halving
