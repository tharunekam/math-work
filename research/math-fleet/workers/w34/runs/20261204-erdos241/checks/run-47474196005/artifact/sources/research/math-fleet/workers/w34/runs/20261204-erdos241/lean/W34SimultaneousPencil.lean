import W34CubicPencil

/-! # The leading discriminant terms for simultaneous Bose–Chowla products -/

namespace W34SimultaneousPencil

open W34CubicPencil

variable {K : Type*} [Field K]

def pencil (a b c u v w z y : K) :=
  (y-z)*(a*y^2+b*y+c) + (1-a)*mono u v w y

theorem monic_form (a b c u v w z y : K) :
    pencil a b c u v w z y =
      mono (b+(1-a)*u-a*z) (c+(1-a)*v-b*z) ((1-a)*w-c*z) y := by
  unfold pencil mono
  ring

theorem pencil_value {a b c u v w κ θ r s z : K}
    (hm : mono u v w θ = 0)
    (hp : a*θ^2+b*θ+c = κ*(θ-r)*(θ-s)) :
    pencil a b c u v w z θ = κ*(θ-r)*(θ-s)*(θ-z) := by
  unfold pencil
  rw [hp, hm]
  ring

def reciprocalDisc (A B C a b c t : K) :=
  (A*t-a)^2*(B*t-b)^2 - 4*t*(B*t-b)^3 - 4*(A*t-a)^3*(C*t-c)
    - 27*t^2*(C*t-c)^2 + 18*t*(A*t-a)*(B*t-b)*(C*t-c)

theorem reciprocal_value (A B C a b c t : K) (ht : t ≠ 0) :
    reciprocalDisc A B C a b c t =
      t^4 * disc (A-a/t) (B-b/t) (C-c/t) := by
  unfold reciprocalDisc disc
  field_simp [ht]
  ring

theorem quartic_leading (A B C a b c : K) :
    reciprocalDisc A B C a b c 0 = a^2*(b^2-4*a*c) := by
  unfold reciprocalDisc
  ring

theorem coalesced_linear (A B C a t : K) :
    reciprocalDisc A B C a 0 0 t = t*(4*a^3*C +
      t*(a^2*(B^2-12*A*C) +
        t*(-2*a*A*B^2+12*a*A^2*C-18*a*B*C+t*disc A B C))) := by
  unfold reciprocalDisc disc
  ring

theorem distinct_slopes {a m l k : K} (ha : a ≠ 0) (hm : m ≠ 0)
    (hl : l ≠ 0) (hk : k ≠ 0) (hne : l ≠ k) :
    a*m*(1/l-a) ≠ a*m*(1/k-a) := by
  intro he
  have he' := mul_left_cancel₀ (mul_ne_zero ha hm) he
  have hinv : (1:K)/l = 1/k := by linear_combination he'
  apply hne
  field_simp [hl,hk] at hinv
  exact hinv.symm

end W34SimultaneousPencil
