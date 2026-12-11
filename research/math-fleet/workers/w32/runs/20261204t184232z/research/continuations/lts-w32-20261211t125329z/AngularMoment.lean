import Mathlib

namespace Fleet661

/-- A fixed element is fixed by every natural power of the multiplier. -/
theorem angular_moment_pow_mul_fixed {R : Type*} [CommMonoid R]
    (a u : R) (h : a*u=u) (n : ℕ) : a^n*u=u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, ih]

/-- First-order binomial expansion with a square-zero perturbation fixed by the real part. -/
theorem angular_moment_square_zero_pow {R : Type*} [CommRing R]
    (a u : R) (ha : a*u=u) (hu : u*u=0) (n : ℕ) :
    (a+u)^n=a^n+(n:R)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := angular_moment_pow_mul_fixed a u ha n
    have hc : u*a=u := by simpa [mul_comm] using ha
    calc
      (a+u)^(n+1)=(a^n+(n:R)*u)*(a+u) := by rw [pow_succ, ih]
      _=a^n*a+a^n*u+(n:R)*(u*a)+(n:R)*(u*u) := by ring
      _=a^(n+1)+(↑(n+1):R)*u := by
        rw [hn, hc, hu, pow_succ, Nat.cast_succ]
        ring

/-- Exact angular first-order expansion of a common-total conjugate orbit. -/
theorem angular_moment_conjugate_pow {R : Type*} [CommRing R]
    (a u : R) (ha : a*u=u) (hu : u*u=0) (j k : ℕ) :
    -((a+u)^j*(a-u)^k) = -a^(j+k)-((j:R)-(k:R))*u := by
  have hn : a*(-u)=-u := by rw [mul_neg, ha]
  have hn2 : (-u)*(-u)=0 := by simpa using hu
  have hj := angular_moment_pow_mul_fixed a u ha j
  have hk := angular_moment_pow_mul_fixed a u ha k
  rw [sub_eq_add_neg, angular_moment_square_zero_pow a u ha hu j,
    angular_moment_square_zero_pow a (-u) hn hn2 k, pow_add]
  calc
    -((a^j+(j:R)*u)*(a^k+(k:R)*(-u))) =
        -(a^j*a^k)+(k:R)*(a^j*u)-(j:R)*(a^k*u)+(j:R)*(k:R)*(u*u) := by ring
    _ = -(a^j*a^k)-((j:R)-(k:R))*u := by
      rw [hj, hk, hu]
      ring

/-- The split norm changes linearly under a square-zero perturbation. -/
theorem angular_moment_split_norm_delta {R : Type*} [CommRing R]
    (a b x y t : R) (ht : t*t=0) :
    (a+t*x)*(b+t*y)-a*b=t*(a*y+b*x) := by
  linear_combination x*y*ht

/-- A common shift annihilating both component differences preserves their norm difference. -/
theorem angular_moment_split_shift_invariant {R : Type*} [CommRing R]
    (a b c d x y : R) (hx : x*(b-d)=0) (hy : y*(a-c)=0) :
    (a+x)*(b+y)-(c+x)*(d+y)=a*b-c*d := by
  linear_combination hx+hy

/-- Decode the right moment first, then the left, at an opposing inside prime. -/
theorem angular_moment_two_stage_decode {R : Type*} [CommRing R] [IsDomain R]
    (i j beta cA cB : R) (hb : beta≠0) (ha : cA≠0) (hc : cB≠0)
    (hB : cB*j=0) (hA : cA*(j-beta*i)=0) : i=0 ∧ j=0 := by
  have hj := (mul_eq_zero.mp hB).resolve_left hc
  have hd := (mul_eq_zero.mp hA).resolve_left ha
  have hi : beta*i=0 := by linear_combination -hd+hj
  exact ⟨(mul_eq_zero.mp hi).resolve_left hb, hj⟩

end Fleet661
