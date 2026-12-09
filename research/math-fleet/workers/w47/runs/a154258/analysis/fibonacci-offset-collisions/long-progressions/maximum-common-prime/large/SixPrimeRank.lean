import Positive
import SixStepPolynomial
import Mathlib.Algebra.Field.ZMod

namespace A154258.MaximumCommonPrime

/-- A Fibonacci rank of apparition exists for every positive modulus. -/
theorem fibonacci_rank (q : ℕ) (hq : q ≠ 0) :
    ∃ r > 0, ∀ n : ℕ, q ∣ Nat.fib n ↔ r ∣ n := by
  classical
  obtain ⟨d,hd,period⟩ := A154258.fib_period_multiple q hq
  have exists_zero : ∃ k : ℕ, 0 < k ∧ q ∣ Nat.fib k := by
    refine ⟨d,hd,Nat.modEq_zero_iff_dvd.mp ?_⟩
    simpa using period 0 1
  let r := Nat.find exists_zero
  have spec : 0 < r ∧ q ∣ Nat.fib r := Nat.find_spec exists_zero
  refine ⟨r,spec.1,?_⟩
  intro n
  constructor
  · intro hn
    have common : q ∣ Nat.fib (n.gcd r) := by
      rw [Nat.fib_gcd]
      exact Nat.dvd_gcd hn spec.2
    have smallest : r ≤ n.gcd r := Nat.find_min' exists_zero
      ⟨Nat.gcd_pos_of_pos_right n spec.1,common⟩
    exact Nat.gcd_eq_right_iff_dvd.mp (Nat.le_antisymm (Nat.gcd_le_right n spec.1) smallest)
  · intro hr
    exact dvd_trans spec.2 (Nat.fib_dvd hr)

/-- At a prime factor of the step, divisibility of the half-index Fibonacci
number selects the exact signed linear equation of the starting offset. -/
theorem exact_local_equations (q k : ℕ) [Fact q.Prime]
    (step_zero : q ∣ Nat.fib (2*k+4)) :
    let x : ZMod q := (Nat.fib (2*k+3):ZMod q)+(Nat.fib k:ZMod q)^2
    let e : ZMod q := (-1:ZMod q)^k
    (q ∣ Nat.fib (k+2) → x=2*e) ∧ (¬q ∣ Nat.fib (k+2) → 5*x= -14*e) := by
  let u : ZMod q := Nat.fib k
  let v : ZMod q := Nat.fib (k+1)
  let e : ZMod q := (-1:ZMod q)^k
  let x : ZMod q := (u+v)^2+v^2+u^2
  have hs : (Nat.fib (2*k+3):ZMod q)=(u+v)^2+v^2 := by
    rw [offset_square_start]
    simp only [Nat.cast_add,Nat.cast_pow] <;> rfl
  have ds : (Nat.fib (2*k+4):ZMod q)=(u+v)*(u+3*v) := by
    rw [offset_product_step]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> rfl
  have det : v^2-u*v-u^2=e := by
    have t := congrArg (fun z : ℤ => (z:ZMod q)) (offset_cassini k)
    push_cast at t
    exact t
  have hf : (u+v)*(u+3*v)=0 := by
    rw [← ds]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr step_zero
  have hu : q ∣ Nat.fib (k+2) ↔ u+v=0 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.fib_add_two, Nat.cast_add]
  dsimp only
  rw [hs]
  change (_ → x=2*e) ∧ (_ → 5*x= -14*e)
  constructor
  · intro h
    have eq := hu.mp h
    calc
      x = 4*u*(u+v)+2*(v^2-u*v-u^2) := by dsimp [x]; ring
      _ = 2*e := by rw [eq,det]; ring
  · intro h
    have eq : u+3*v=0 := (mul_eq_zero.mp hf).resolve_left (fun a => h (hu.mpr a))
    calc
      5*x = -4*(u-2*v)*(u+3*v)-14*(v^2-u*v-u^2) := by dsimp [x]; ring
      _ = -14*e := by rw [eq,det]; ring

#print axioms fibonacci_rank
#print axioms exact_local_equations
end A154258.MaximumCommonPrime
