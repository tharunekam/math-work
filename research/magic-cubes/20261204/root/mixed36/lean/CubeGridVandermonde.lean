prelude
import Init.Data.Nat.Gcd
namespace CubeGridResearch.MixedDenominators
private theorem cubeIncrement (a b : Nat) :
    (a+b)^3 = a^3 + b*((a+b)^2 + a*(a+b) + a^2) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm]
private theorem slopes (x h k : Nat) :
    ((x+h)+k)^2 + (x+h)*((x+h)+k) + (x+h)^2 =
    ((x+h)^2 + x*(x+h) + x^2) + (h+k)*(x+(x+h)+((x+h)+k)) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_comm]
private theorem combine (a A B h k t : Nat) (hs : B = A + (h+k)*t) :
  h*((a+h*A)+k*B) + k*a = (h+k)*(a+h*A) + h*k*(h+k)*t := by
  subst B
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm]
theorem cubicIdentity (x h k : Nat) :
    h*((x+h)+k)^3 + k*x^3 =
      (h+k)*(x+h)^3 + h*k*(h+k)*(x+(x+h)+((x+h)+k)) := by
  let y := x+h
  let z := y+k
  let A := y^2 + x*y + x^2
  let B := z^2 + y*z + y^2
  have hy : y^3 = x^3 + h*A := cubeIncrement x h
  have hz : z^3 = y^3 + k*B := cubeIncrement y k
  change h*z^3+k*x^3=(h+k)*y^3+h*k*(h+k)*(x+y+z)
  rw [hz,hy]
  exact combine (x^3) A B h k (x+y+z) (slopes x h k)
theorem vandermonde {x y z h k : Nat} (hy : y = x+h) (hz : z=y+k) :
    h*z^3 + k*x^3 = (h+k)*y^3 + h*k*(h+k)*(x+y+z) := by
  subst z
  subst y
  exact cubicIdentity x h k

theorem gap_denominator_dvd {a b E : Nat} (hc : Nat.gcd a b = 1) (hd : b ∣ E*a) :
    b ∣ E := by
  have h := (Nat.dvd_mul_gcd_iff_dvd_mul (k := b) (n := E) (m := a)).2 hd
  rwa [Nat.gcd_comm b a, hc, Nat.mul_one] at h

#print axioms vandermonde
#print axioms gap_denominator_dvd
end CubeGridResearch.MixedDenominators
