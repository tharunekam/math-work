import SixInfiniteFamilies
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod

namespace A154258.MaximumCommonPrime
theorem offset_square_start (k : ℕ) :
    Nat.fib (2*k+3) = (Nat.fib k+Nat.fib (k+1))^2+Nat.fib (k+1)^2 := by
  rw [show 2*k+3 = 2*(k+1)+1 by omega, Nat.fib_two_mul_add_one]
  change Nat.fib (k+2)^2+Nat.fib (k+1)^2 = _
  rw [Nat.fib_add_two]

theorem offset_product_step (k : ℕ) :
    Nat.fib (2*k+4) = (Nat.fib k+Nat.fib (k+1))*(Nat.fib k+3*Nat.fib (k+1)) := by
  rw [show 2*k+4 = (k+1)+(k+2)+1 by omega, Nat.fib_add]
  change Nat.fib (k+1)*Nat.fib (k+2)+Nat.fib (k+2)*Nat.fib (k+3) = _
  have three : Nat.fib (k+3) = Nat.fib (k+1)+Nat.fib (k+2) := Nat.fib_add_two
  rw [three, Nat.fib_add_two (n:=k)]
  ring

/-- Cassini's determinant in the consecutive pair used by this six-term family.
The induction is the one in the W47 certificate PeriodicHoles. -/
theorem offset_cassini (k : ℕ) :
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
    exact_mod_cast offset_square_start k
  have hd : (Nat.fib (2*k+4):ℤ)=(u+v)*(u+3*v) := by
    dsimp [u,v]
    exact_mod_cast offset_product_step k
  refine ⟨-16*u*(u-2*v),?_⟩
  have he : v^2-u*v-u^2 = (-1:ℤ)^k := offset_cassini k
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


/-- For every prime factor of the step there are at most four possible residues
for the first offset. The four linear congruences also apply to q = 2 or 5. -/
theorem prime_factor_offset_classes (q j : ℕ) [Fact q.Prime] (hq : q ∣ step 1 j) :
    (start 1 j : ZMod q) = 2 ∨ (start 1 j : ZMod q) = -2 ∨
    5*(start 1 j : ZMod q) = 14 ∨ 5*(start 1 j : ZMod q) = -14 := by
  let x : ZMod q := start 1 j
  have hqz : (q:ℤ) ∣ (step 1 j:ℤ) := by
    obtain ⟨n,hn⟩ := hq
    exact ⟨n,by rw [hn,Nat.cast_mul]⟩
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr
    (dvd_trans hqz (six_family_step_dvd_offset_polynomial j))
  push_cast at hz
  change (x^2-4)*(25*x^2-196)=0 at hz
  have hf : ((x-2)*(x+2))*((5*x-14)*(5*x+14))=0 := by
    calc
      _ = (x^2-4)*(25*x^2-196) := by ring
      _ = 0 := hz
  change x=2 ∨ x=-2 ∨ 5*x=14 ∨ 5*x=-14
  rcases mul_eq_zero.mp hf with h | h
  · rcases mul_eq_zero.mp h with minus | plus
    · exact Or.inl (sub_eq_zero.mp minus)
    · right; left; linear_combination plus
  · rcases mul_eq_zero.mp h with minus | plus
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp minus)))
    · right; right; right; linear_combination plus

#print axioms six_family_step_dvd_offset_polynomial
#print axioms prime_factor_offset_classes
end A154258.MaximumCommonPrime
