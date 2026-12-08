module
prelude
public import Force8191Euler
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Data.AC
import Init.Omega
import Init.RCases
import Init.Classical
import Init.ByCases

public section
namespace Force8191Dyadic
open Force8191Euler

private theorem odd_mul {u v : Nat} (hu : u%2=1) (hv : v%2=1) : u*v%2=1 := by
  rw [Nat.mul_mod, hu, hv]

private theorem odd41 (e : Nat) : 41^e%2=1 := by
  induction e with
  | zero => decide
  | succ e ih => rw [Nat.pow_succ]; exact odd_mul ih (by decide)

private theorem cancel_odd {s t k : Nat} (hk : k%2=1) (h : 2^s ∣ 2^t * k) : s ≤ t := by
  apply Classical.byContradiction
  intro negative
  have lift : 2^(t+1) ∣ 2^s := Nat.pow_dvd_pow 2 (by omega)
  have hh := Nat.dvd_trans lift h
  rw [Nat.pow_succ] at hh
  have d : 2 ∣ k := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0<2)) hh
  have z := Nat.mod_eq_zero_of_dvd d
  omega

/-- The nine core successors contain 21 factors of two. The repeated-prime
factor contributes one more. Thus the balance itself forces a ≥ 21. -/
theorem dyadic_floor {a e : Nat} (xs : List Nat) (odd : xs.prod%2=1)
    (balance : (2^a+1)*(41^e+1)*eulerNum core*eulerNum xs =
      2*2^a*41^e*core.prod*xs.prod) : 21 ≤ a := by
  have coreD : 2^21 ∣ eulerNum core := by decide +kernel
  have extra : 2 ∣ 41^e+1 := Nat.dvd_of_mod_eq_zero (by have := odd41 e; omega)
  obtain ⟨x,hx⟩ := coreD
  obtain ⟨y,hy⟩ := extra
  have left : 2^22 ∣ (2^a+1)*(41^e+1)*eulerNum core*eulerNum xs := by
    refine ⟨(2^a+1)*y*x*eulerNum xs, ?_⟩
    rw [hx,hy,show (2:Nat)^22 = 2*2^21 by decide]
    ac_rfl
  rw [balance] at left
  have Kodd := odd_mul (odd_mul (odd41 e) (by decide +kernel : core.prod%2=1)) odd
  have h : 2^22 ∣ 2^(a+1)*(41^e*core.prod*xs.prod) := by
    rw [Nat.pow_succ 2 a]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using left
  have := cancel_odd Kodd h
  omega

private theorem prefactor {u v : Nat} (hu : 2^20 ≤ u) (hv : 41^4 ≤ v) :
    1000000*(u+1)*(v+1)*eulerNum core < 999825*(2*u*v)*core.prod := by
  let U := 2^20
  let V := 41^4
  have bu : (u+1)*U ≤ (U+1)*u := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm u]; omega
  have bv : (v+1)*V ≤ (V+1)*v := by rw [Nat.add_one_mul,Nat.add_one_mul,Nat.mul_comm v]; omega
  have num : 1000000*(U+1)*(V+1)*eulerNum core < 999825*(2*U*V)*core.prod := by decide +kernel
  have pu : 0<u := by omega
  have pv : 0<v := by omega
  apply Nat.lt_of_mul_lt_mul_right (a:=U*V)
  calc
    _ = (1000000*eulerNum core)*(((u+1)*U)*((v+1)*V)) := by ac_rfl
    _ ≤ (1000000*eulerNum core)*(((U+1)*u)*((V+1)*v)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul bu bv)
    _ = (1000000*(U+1)*(V+1)*eulerNum core)*(u*v) := by ac_rfl
    _ < (999825*(2*U*V)*core.prod)*(u*v) := Nat.mul_lt_mul_of_pos_right num (Nat.mul_pos pu pv)
    _ = _ := by ac_rfl

/-- The exact unitary-perfect product contradicts the residual bound. -/
private theorem impossible {u v : Nat} (hu : 2^20 ≤ u) (hv : 41^4 ≤ v)
    (xs : List Nat) (positive : 0 < xs.prod)
    (cap : 999825 * eulerNum xs ≤ 1000000*xs.prod)
    (balance : (u+1)*(v+1)*eulerNum core*eulerNum xs = 2*u*v*core.prod*xs.prod) : False := by
  have total := Nat.mul_lt_mul_of_pos_right (prefactor hu hv) positive
  have contradiction : 999825*(2*u*v*core.prod*xs.prod) < 999825*(2*u*v*core.prod*xs.prod) := by
    calc
      _ = ((u+1)*(v+1)*eulerNum core)*(999825*eulerNum xs) := by rw [← balance]; ac_rfl
      _ ≤ ((u+1)*(v+1)*eulerNum core)*(1000000*xs.prod) := Nat.mul_le_mul_left _ cap
      _ = (1000000*(u+1)*(v+1)*eulerNum core)*xs.prod := by ac_rfl
      _ < (999825*(2*u*v)*core.prod)*xs.prod := total
      _ = _ := by ac_rfl
  exact Nat.lt_irrefl _ contradiction


/-- The Euler test requires only e ≥ 4 once the core is present. -/
theorem excludes_small_mass {a e : Nat} (he : 4 ≤ e) (xs : List Nat)
    (odd : xs.prod%2=1)
    (cap : 999825 * eulerNum xs ≤ 1000000*xs.prod)
    (balance : (2^a+1)*(41^e+1)*eulerNum core*eulerNum xs =
      2*2^a*41^e*core.prod*xs.prod) : False := by
  have low := dyadic_floor xs odd balance
  have hu : 2^20 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
  have hv : 41^4 ≤ 41^e := Nat.pow_le_pow_right (by decide) he
  exact impossible hu hv xs (by omega) cap balance

end Force8191Dyadic
