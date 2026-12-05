module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
namespace A154258.IndexObstructions

/-- A prime-index Fibonacci number shares no nontrivial divisor with a Fibonacci
number whose index is not a multiple of that prime. -/
theorem index_dvd_of_fib_divisors {q p n : Nat} (hq : q.Prime) (hp : p.Prime)
    (hfq : p ∣ Nat.fib q) (hfn : p ∣ Nat.fib n) : q ∣ n := by
  by_contra h
  have cop := hq.coprime_iff_not_dvd.mpr h
  have fact := Nat.dvd_gcd hfq hfn
  rw [← Nat.fib_gcd, cop.gcd_eq_one, Nat.fib_one] at fact
  exact hp.not_dvd_one fact

/-- In a residue class chosen to absorb a fixed shift, a prime residual on a
divisible free term equals the chosen prime divisor. -/
theorem exceptional_residual {p a x y n : Nat} (hp : p.Prime) (ha : a.Prime)
    (divides : p ∣ y) (cong : n ≡ x [MOD p]) (eqn : a+y+x=n) : a=p := by
  have h : a+y+x ≡ x [MOD p] := by simpa only [eqn] using cong
  have d : p ∣ a+y := Nat.add_modEq_right_iff.mp h
  exact ((Nat.prime_dvd_prime_iff_eq hp ha).mp ((Nat.dvd_add_left divides).mp d)).symm

theorem fixed_squared_row {q p a n s t : Nat} (hp : p.Prime) (ha : a.Prime)
    (source : p ∣ Nat.fib q) (index : q ∣ s)
    (cong : n ≡ Nat.fib t ^ 2 [MOD p])
    (eqn : a+Nat.fib s+Nat.fib t^2=n) : a=p :=
  exceptional_residual hp ha (source.trans (Nat.fib_dvd q s index)) cong eqn

theorem fixed_linear_column {q p a n s t : Nat} (hp : p.Prime) (ha : a.Prime)
    (source : p ∣ Nat.fib q) (index : q ∣ t)
    (cong : n ≡ Nat.fib s [MOD p])
    (eqn : a+Nat.fib s+Nat.fib t^2=n) : a=p := by
  have div : p ∣ Nat.fib t^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (source.trans (Nat.fib_dvd q t index)) _
  exact exceptional_residual hp ha div cong (by omega)

end A154258.IndexObstructions

#print axioms A154258.IndexObstructions.index_dvd_of_fib_divisors
#print axioms A154258.IndexObstructions.fixed_squared_row
#print axioms A154258.IndexObstructions.fixed_linear_column
