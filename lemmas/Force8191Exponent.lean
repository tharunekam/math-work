module
prelude
public import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.RCases
import Init.Classical

public section
namespace Force8191Exponent

/-- A single period and a single value certify every exponent in a residue class. -/
private theorem supplies {q m r : Nat} (hq : 1 < q)
    (period : 41^m%q = 1) (value : 41^r%q = q-1) (e : Nat) (eqr : e%m=r) :
    q ∣ 1+41^e := by
  have periodic (k : Nat) : 41^(m*k+r)%q=q-1 := by
    induction k with
    | zero => simpa using value
    | succ k ih =>
      rw [show m*(k+1)+r = (m*k+r)+m by rw [Nat.mul_succ]; omega,
        Nat.pow_add, Nat.mul_mod, ih, period, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  have h := periodic (e/m)
  rw [show m*(e/m)+r=e by rw [← eqr, Nat.div_add_mod]] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, Nat.mod_eq_of_lt hq, h]
  have : 1+(q-1)=q := by omega
  rw [this, Nat.mod_self]

theorem four_dvd (e : Nat) (no3 : ¬3 ∣ 1+41^e) (no29 : ¬29 ∣ 1+41^e) : 4 ∣ e := by
  have even : e%2 ≠ 1 := fun h => no3 (supplies (m:=2) (r:=1)
    (by decide) (by decide) (by decide) e h)
  have pair : e%4 ≠ 2 := fun h => no29 (supplies (m:=4) (r:=2)
    (by decide) (by decide) (by decide) e h)
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem four_le (e : Nat) (he : 0 < e) (no3 : ¬3 ∣ 1+41^e) (no29 : ¬29 ∣ 1+41^e) : 4 ≤ e :=
  Nat.le_of_dvd he (four_dvd e no3 no29)

/-- Two further exclusions from the same registered small-prime set sharpen
the forced exponent to a multiple of sixteen. -/
theorem sixteen_dvd (e : Nat) (no3 : ¬3 ∣ 1+41^e) (no29 : ¬29 ∣ 1+41^e)
    (no137 : ¬137 ∣ 1+41^e) (no17 : ¬17 ∣ 1+41^e) : 16 ∣ e := by
  have four := four_dvd e no3 no29
  have a : e%8 ≠ 4 := fun h => no137 (supplies (m:=8) (r:=4)
    (by decide) (by decide +kernel) (by decide +kernel) e h)
  have b : e%16 ≠ 8 := fun h => no17 (supplies (m:=16) (r:=8)
    (by decide) (by decide +kernel) (by decide +kernel) e h)
  exact Nat.dvd_of_mod_eq_zero (by omega)

end Force8191Exponent
