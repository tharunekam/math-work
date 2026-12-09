import SixInfiniteFamilies
import Mathlib.Tactic.LinearCombination

namespace A154258.MaximumCommonPrime
private theorem square_start (k : ℕ) :
    Nat.fib (2*k+3) = (Nat.fib k+Nat.fib (k+1))^2+Nat.fib (k+1)^2 := by
  rw [show 2*k+3 = 2*(k+1)+1 by omega, Nat.fib_two_mul_add_one]
  change Nat.fib (k+2)^2+Nat.fib (k+1)^2 = _
  rw [Nat.fib_add_two]

private theorem product_step (k : ℕ) :
    Nat.fib (2*k+4) = (Nat.fib k+Nat.fib (k+1))*(Nat.fib k+3*Nat.fib (k+1)) := by
  rw [show 2*k+4 = (k+1)+(k+2)+1 by omega, Nat.fib_add]
  change Nat.fib (k+1)*Nat.fib (k+2)+Nat.fib (k+2)*Nat.fib (k+3) = _
  have three : Nat.fib (k+3) = Nat.fib (k+1)+Nat.fib (k+2) := Nat.fib_add_two
  rw [three, Nat.fib_add_two (n:=k)]
  ring

/-- Cassini's determinant in the consecutive pair used by this six-term family.
The induction is the one in the W47 certificate PeriodicHoles. -/
private theorem cassini (k : ℕ) :
    (Nat.fib (k+1):ℤ)^2-(Nat.fib k:ℤ)*Nat.fib (k+1)-(Nat.fib k:ℤ)^2 = (-1:ℤ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+1 = k+2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ (-1:ℤ) k, ← ih]
    ring

private def indexed_start (k : ℕ) : ℤ := (Nat.fib (2*k+3):ℤ)+(Nat.fib k:ℤ)^2

/-- The Fibonacci step divides a signed quadratic expression in the initial offset. -/
theorem step_dvd_signed (k : ℕ) :
    (Nat.fib (2*k+4):ℤ) ∣ (indexed_start k-2*(-1:ℤ)^k)*(5*indexed_start k+14*(-1:ℤ)^k) := by
  let u : ℤ := Nat.fib k
  let v : ℤ := Nat.fib (k+1)
  have hs : (Nat.fib (2*k+3):ℤ)=(u+v)^2+v^2 := by
    dsimp [u,v]
    exact_mod_cast square_start k
  have hd : (Nat.fib (2*k+4):ℤ)=(u+v)*(u+3*v) := by
    dsimp [u,v]
    exact_mod_cast product_step k
  refine ⟨-16*u*(u-2*v),?_⟩
  have he : v^2-u*v-u^2 = (-1:ℤ)^k := cassini k
  unfold indexed_start
  rw [← he,hs,hd]
  change (((u+v)^2+v^2+u^2)-2*(v^2-u*v-u^2))*
    (5*((u+v)^2+v^2+u^2)+14*(v^2-u*v-u^2)) = ((u+v)*(u+3*v))*(-16*u*(u-2*v))
  ring

private theorem step_dvd_quartic (k : ℕ) :
    (Nat.fib (2*k+4):ℤ) ∣ (indexed_start k^2-4)*(25*indexed_start k^2-196) := by
  let x := indexed_start k
  let e := (-1:ℤ)^k
  have he : e^2=1 := by
    dsimp [e]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have eq : (x^2-4)*(25*x^2-196) = ((x-2*e)*(5*x+14*e))*((x+2*e)*(5*x-14*e)) := by
    calc
      _ = (x^2-4*e^2)*(25*x^2-196*e^2) := by rw [he]; ring
      _ = _ := by ring
  change (Nat.fib (2*k+4):ℤ) ∣ (x^2-4)*(25*x^2-196)
  rw [eq]
  exact dvd_mul_of_dvd_left (step_dvd_signed k) _

/-- The spacing in the odd six-term family imposes this universal congruence
on the ordinary Fibonacci-plus-square offset of the first term. -/
theorem six_family_step_dvd_offset_polynomial (j : ℕ) :
    (step 1 j:ℤ) ∣ ((start 1 j:ℤ)^2-4)*(25*(start 1 j:ℤ)^2-196) := by
  have h := step_dvd_quartic (3*j+4)
  unfold indexed_start at h
  rw [show 2*(3*j+4)+4 = 6*j+12 by omega,show 2*(3*j+4)+3 = 6*j+11 by omega] at h
  change (Nat.fib (6*j+12):ℤ) ∣
    (((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ℤ)^2-4)*
    (25*((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ℤ)^2-196)
  simpa only [Nat.cast_add,Nat.cast_pow] using h

#print axioms six_family_step_dvd_offset_polynomial
end A154258.MaximumCommonPrime
