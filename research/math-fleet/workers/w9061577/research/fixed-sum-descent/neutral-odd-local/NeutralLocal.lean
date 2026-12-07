import Mathlib

namespace SquarePyramidal.NeutralLocal

/-- Numerator minus an integral multiple of the denominator of x(2P), at x(P)=u/v. -/
def difference (T B u v x : ℤ) : ℤ :=
  (u^2+T^2*v^2)^2-8*B*u*v^3-4*x*v*(u^3-T^2*u*v^2+B*v^3)

private theorem odd_left (k g a v x : ℤ) :
    difference (4*k+2) (64*g) (2*a+1) v x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

private theorem four_left (k g a b x : ℤ) :
    difference (4*k+2) (64*g) (4*a) (2*b+1) x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

private theorem two_left (k g a b x : ℤ) :
    difference (4*k+2) (64*g) (4*a+2) (2*b+1) x ≠ 0 := by
  intro h
  unfold difference at h
  ring_nf at h
  omega

/-- At any primitive rational abscissa of a point on y²=x³−T²x+B with
T≡2 mod 4 and 64|B, the duplication numerator cannot equal an integral
multiple of its denominator. Includes the projective parameter at infinity. -/
theorem no_integral_double (k g u v x : ℤ) (prim : u%2=1 ∨ v%2=1) :
    difference (4*k+2) (64*g) u v x ≠ 0 := by
  by_cases h : u%2=1
  · obtain ⟨a, rfl⟩ : ∃ a : ℤ, u=2*a+1 := ⟨u/2, by omega⟩
    exact odd_left k g a v x
  · have hv : v%2=1 := prim.resolve_left h
    obtain ⟨b, rfl⟩ : ∃ b : ℤ, v=2*b+1 := ⟨v/2, by omega⟩
    rcases (show u=4*(u/4) ∨ u=4*(u/4)+2 by omega) with h0 | h2
    · exact h0 ▸ four_left k g (u/4) b x
    · exact h2 ▸ two_left k g (u/4) b x

theorem midpoint_26069 (u v x : ℤ) (prim : u%2=1 ∨ v%2=1) :
    difference (6*26069) ((6*26069)^3*(210768-2*26069^3+2*26069)) u v x ≠ 0 := by
  convert no_integral_double 39103
    (((6*26069)^3*(210768-2*26069^3+2*26069) : ℤ)/64) u v x prim using 1 <;> norm_num

#print axioms no_integral_double
#print axioms midpoint_26069
end SquarePyramidal.NeutralLocal
