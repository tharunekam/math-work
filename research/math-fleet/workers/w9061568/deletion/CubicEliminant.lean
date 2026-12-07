import Mathlib

namespace FourPointLines.CubicEliminant

variable {K : Type*} [Field K]

def cubic (a b c e y : K) := a*y^3+b*y^2+c*y+e
def hessianCoeff (a b c : K) := b^2-3*a*c
def constantCoeff (a b c e : K) := 2*b^3-9*a*b*c+27*a^2*e
def disc (a b c e : K) := b^2*c^2-4*a*c^3-4*b^3*e-27*a^2*e^2+18*a*b*c*e

theorem shift_identity (a b c e y : K) :
    (3*a*y+b)^3-3*hessianCoeff a b c*(3*a*y+b)+constantCoeff a b c e =
      27*a^2*cubic a b c e y := by
  unfold hessianCoeff constantCoeff cubic
  ring

theorem discriminant_identity (a b c e : K) :
    (constantCoeff a b c e)^2 = 4*(hessianCoeff a b c)^3-27*a^2*disc a b c e := by
  unfold constantCoeff hessianCoeff disc
  ring

/-- A rationally specified anharmonic invariant gives a root of the
depressed cubic in the ground field, including the harmonic cases. -/
theorem depressed_root {H Q k : K} (hH : H ≠ 0) (hA : k^2-k+1 ≠ 0)
    (matched : Q^2*(k^2-k+1)^3 = H^3*((k+1)*((2*k-1)*(k-2)))^2) :
    ∃ z : K, z^3-3*H*z+Q=0 := by
  let A := k^2-k+1
  let u := (2*k-1)*(k-2)
  change Q^2*A^3 = H^3*((k+1)*u)^2 at matched
  by_cases hu : u=0
  · have hz : Q^2*A^3=0 := by simpa [hu] using matched
    have hq : Q=0 := by
      by_contra hq
      exact (mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 3 hA)) hz
    exact ⟨0,by simp [hq]⟩
  · refine ⟨Q*A/(H*u),?_⟩
    have power : (Q*A/(H*u))^3=Q*(k+1)^2/u := by
      rw [div_pow,div_eq_div_iff (pow_ne_zero _ (mul_ne_zero hH hu)) hu]
      calc
        _ = (Q*u)*(Q^2*A^3) := by ring
        _ = _ := by rw [matched]; ring
    rw [power]
    field_simp [hH,hu]
    dsimp [A,u]
    ring

theorem root_from_fiber_invariant [CharZero K] {a b c e k : K}
    (ha : a ≠ 0) (hH : hessianCoeff a b c ≠ 0) (hA : k^2-k+1 ≠ 0)
    (fiber : (hessianCoeff a b c)^3*(k*(1-k))^2 =
      a^2*disc a b c e*(k^2-k+1)^3) :
    ∃ y : K, cubic a b c e y=0 := by
  have anharmonic : ((k+1)*((2*k-1)*(k-2)))^2 =
      4*(k^2-k+1)^3-27*(k*(1-k))^2 := by ring
  have matched : (constantCoeff a b c e)^2*(k^2-k+1)^3 =
      (hessianCoeff a b c)^3*((k+1)*((2*k-1)*(k-2)))^2 := by
    rw [discriminant_identity,anharmonic]
    linear_combination 27*fiber
  obtain ⟨z,hz⟩ := depressed_root hH hA matched
  let y := (z-b)/(3*a)
  have coord : 3*a*y+b=z := by dsimp [y]; field_simp [ha]; ring
  have shifted := shift_identity a b c e y
  rw [coord,hz] at shifted
  exact ⟨y,(mul_eq_zero.mp shifted.symm).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))⟩

#print axioms shift_identity
#print axioms discriminant_identity
#print axioms depressed_root
#print axioms root_from_fiber_invariant
end FourPointLines.CubicEliminant
