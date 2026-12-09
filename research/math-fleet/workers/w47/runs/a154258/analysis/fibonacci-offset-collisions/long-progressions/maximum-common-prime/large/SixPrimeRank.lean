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

/-- Divisibility by the half index is detected by the parity of the full-rank quotient. -/
private theorem half_divides {r h t : ℕ} (hr : 0<r) (eq : 6*t=r*h) :
    r ∣ 3*t ↔ 2 ∣ h := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left hr ?_⟩
    calc
      r*h = 6*t := eq.symm
      _ = 2*(3*t) := by ring
      _ = r*(2*u) := by rw [hu]; ring
  · rintro ⟨u,rfl⟩
    refine ⟨u,Nat.eq_of_mul_eq_mul_left (by decide : 0<2) ?_⟩
    calc
      2*(3*t)=6*t := by ring
      _ = r*(2*u) := eq
      _ = 2*(r*u) := by ring

private theorem rank_parities (r h t : ℕ) (eq : 6*t=r*h) :
    (h%2=0 → t%2=1 → r%2=1) ∧
    (h%2=1 → t%2=1 → r%4=2) ∧
    (h%2=1 → t%2=0 → r%4=0) := by
  have md : (r%4*(h%4))%4 = (6*t)%4 := by rw [← Nat.mul_mod,eq]
  have rr : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3 := by omega
  have hh : h%4=0 ∨ h%4=1 ∨ h%4=2 ∨ h%4=3 := by omega
  rcases rr with rr|rr|rr|rr <;> rcases hh with hh|hh|hh|hh <;>
    rw [rr,hh] at md <;> norm_num at md <;> omega

private theorem parity_sign (q n : ℕ) :
    ((-1:ZMod q)^n = if n%2=0 then 1 else -1) := by
  by_cases even : n%2=0
  · rw [if_pos even,show n = 2*(n/2) by omega,pow_mul]
    norm_num
  · rw [if_neg even,show n = 2*(n/2)+1 by omega,pow_succ,pow_mul]
    norm_num

/-- Necessary prime residue classes, selected by the rank modulo four. -/
theorem prime_rank_upper (q r j : ℕ) [Fact q.Prime] (hr : 0<r)
    (rank : ∀ n, q ∣ Nat.fib n ↔ r ∣ n) (hd : q ∣ step 1 j) :
    let x : ZMod q := start 1 j
    x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14) := by
  let t := j+2
  let x : ZMod q := start 1 j
  have whole : q ∣ Nat.fib (6*t) := by
    change q ∣ Nat.fib (6*j+12) at hd
    rwa [show 6*t=6*j+12 by dsimp [t]; omega]
  obtain ⟨h,eq⟩ := (rank _).mp whole
  have eq' : 6*t=r*h := eq
  obtain ⟨a,b,c⟩ := rank_parities r h t eq'
  have half : q ∣ Nat.fib (3*t) ↔ 2 ∣ h := (rank _).trans (half_divides hr eq')
  have raw := exact_local_equations q (3*j+4)
    (by rwa [show 2*(3*j+4)+4=6*t by dsimp [t]; omega])
  dsimp only at raw
  rw [show 2*(3*j+4)+3=6*j+11 by omega, show 3*j+4+2=3*t by dsimp [t]; omega,
    parity_sign q (3*j+4), show (3*j+4)%2=t%2 by dsimp [t]; omega] at raw
  have hx : x=(Nat.fib (6*j+11):ZMod q)+(Nat.fib (3*j+4):ZMod q)^2 := by
    change ((Nat.fib (6*j+11)+Nat.fib (3*j+4)^2:ℕ):ZMod q)=_
    push_cast <;> rfl
  change x=2 ∨ (r%2=1 ∧ x= -2) ∨ (r%4=2 ∧ 5*x=14) ∨ (r%4=0 ∧ 5*x= -14)
  rw [← hx] at raw
  by_cases eh : h%2=0
  · have ax := raw.1 (half.mpr (Nat.dvd_of_mod_eq_zero eh))
    by_cases et : t%2=0
    · exact Or.inl (by simpa [et] using ax)
    · refine Or.inr (Or.inl ⟨a eh (by omega),?_⟩)
      simpa [et] using ax
  · have ax := raw.2 (fun h0 => eh (Nat.mod_eq_zero_of_dvd (half.mp h0)))
    by_cases et : t%2=0
    · refine Or.inr (Or.inr (Or.inr ⟨c (by omega) et,?_⟩))
      simpa [et] using ax
    · refine Or.inr (Or.inr (Or.inl ⟨b (by omega) (by omega),?_⟩))
      simpa [et] using ax

#print axioms prime_rank_upper
#print axioms fibonacci_rank
#print axioms exact_local_equations
end A154258.MaximumCommonPrime
