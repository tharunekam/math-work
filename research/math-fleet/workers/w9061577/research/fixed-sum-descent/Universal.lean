import Mathlib

namespace W9061577.FixedSumDescent

open Polynomial

def halving {K : Type*} [CommRing K] (j z d t : K) : K :=
  t^4+36*j*z*t^2+288*j^2*d*t+36*j^2*(4-3*z^2)

def normalized {K : Type*} [CommRing K] (z d t u : K) : K :=
  u^2+6*z*u+4-3*z^2+8*d*t

private theorem at_three : ∀ j z d t u : ZMod 3,
    halving j z d t = 0 → normalized z d t u ≠ 0 := by decide

private theorem integer_incompatibility (j z d t u : ℤ)
    (h : halving j z d t = 0) (hu : normalized z d t u = 0) : False := by
  have h₁ : halving (j : ZMod 3) z d t = 0 := by
    have hm := congrArg (Int.castRingHom (ZMod 3)) h
    norm_num [halving] at hm ⊢
    exact hm
  apply at_three j z d t u h₁
  have hm := congrArg (Int.castRingHom (ZMod 3)) hu
  norm_num [normalized] at hm ⊢
  exact hm

/-- The identity 2-descent class can never contain a source point on the
fixed-sum model, for any right-hand side and any nonzero integral j. -/
theorem halving_rational_nonroot (j z d : ℤ) (hj : j ≠ 0) (t : ℚ) :
    halving (j : ℚ) z d t ≠ 0 := by
  intro h
  let P : Polynomial ℤ :=
    X^4+36*C j*C z*X^2+288*(C j)^2*C d*X+36*(C j)^2*(4-3*(C z)^2)
  have hP : P.Monic := by dsimp [P]; monicity!
  have he : aeval t P = 0 := by
    norm_num [P, halving, map_ofNat] at h ⊢
    exact h
  obtain ⟨t', ht, _⟩ := exists_integer_of_is_root_of_monic hP he
  change t = (t' : ℚ) at ht
  rw [ht] at h
  have hZ : halving j z d t' = 0 := by
    apply (Int.cast_injective (α := ℚ))
    unfold halving at h ⊢
    push_cast
    norm_num at h ⊢
    exact h
  let u : ℚ := (t' : ℚ)^2/(6*(j : ℚ))
  have hjQ : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have evalU : normalized (z : ℚ) d t' u =
      halving (j : ℚ) z d t' / (6*(j : ℚ))^2 := by
    unfold normalized halving u
    field_simp [hjQ] <;> ring
  have hu : normalized (z : ℚ) d t' u = 0 := by rw [evalU,h]; simp
  let Q : Polynomial ℤ := X^2+6*C z*X+4-3*(C z)^2+8*C d*C t'
  have hQ : Q.Monic := by dsimp [Q]; monicity!
  have heQ : aeval u Q = 0 := by
    norm_num [Q, normalized, map_ofNat] at hu ⊢
    exact hu
  obtain ⟨u', hu', _⟩ := exists_integer_of_is_root_of_monic hQ heQ
  change u = (u' : ℚ) at hu'
  rw [hu'] at hu
  apply integer_incompatibility j z d t' u' hZ
  apply (Int.cast_injective (α := ℚ))
  unfold normalized at hu ⊢
  push_cast
  norm_num at hu ⊢
  exact hu

private theorem tangent_contact (a x y l : ℚ) (hl : 2*y*l=3*x^2+a) :
    let U := l^2-2*x
    let V := l*(x-U)-y
    (-l)^4-6*U*(-l)^2+8*V*(-l)-3*U^2-4*a = 0 := by
  dsimp
  linear_combination 4*hl

/-- Algebraic doubling on the short model with a=−36j² cannot give the
source-coordinate pair (−6jz,36j²d). -/
theorem fixed_sum_not_double (j z d : ℤ) (hj : j ≠ 0) (x y l : ℚ)
    (hl : 2*y*l=3*x^2+(-36*(j : ℚ)^2))
    (hU : l^2-2*x= -6*(j : ℚ)*z)
    (hV : l*(x-(l^2-2*x))-y=36*(j : ℚ)^2*d) : False := by
  apply halving_rational_nonroot j z d hj (-l)
  have h := tangent_contact (-36*(j : ℚ)^2) x y l hl
  dsimp at h
  rw [hV,hU] at h
  unfold halving
  linear_combination h

end W9061577.FixedSumDescent
