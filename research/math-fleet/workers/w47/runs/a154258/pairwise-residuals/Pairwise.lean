module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section
namespace A154258.Pairwise

/-- A shared odd prime of two residuals lies in a specific residue class
of a prime divisor of the difference of their shifts. -/
theorem coprime_residuals {n x y : Nat} (ordered : x ≤ y) (small : y ≤ n)
    (oddx : Odd (n-x))
    (avoid : ∀ p, p.Prime → Odd p → p ∣ y-x → ¬x ≡ n [MOD p]) :
    (n-x).Coprime (n-y) := by
  apply Nat.coprime_of_dvd
  intro p hp hx hy
  have dd : p ∣ y-x := by
    rw [show y-x = (n-x)-(n-y) by omega]
    exact Nat.dvd_sub hx hy
  have ne : p ≠ 2 := by
    rintro rfl
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := oddx
    omega
  exact avoid p hp (hp.odd_of_ne_two ne) dd ((Nat.modEq_iff_dvd' (by omega)).mpr hx)

/-- A wheel certificate transfers to every sufficiently large input in the class,
including when differences contain higher prime powers than the wheel. -/
theorem wheel_pair {W r n x y e : Nat} (small : y ≤ n) (ordinary : x ≤ r+W)
    (ordered : x ≤ y) (res : n ≡ r [MOD W]) (oddx : Odd (n-x))
    (smooth : y-x ∣ W^e) (safe : (r+W-x).Coprime (Nat.gcd W (y-x))) :
    (n-x).Coprime (n-y) := by
  apply coprime_residuals ordered small oddx
  intro p hp _ hd hxn
  have hw : p ∣ W := hp.dvd_of_dvd_pow (hd.trans smooth)
  have hstep : r+W ≡ r+0 [MOD p] := (Nat.ModEq.refl _).add hw.modEq_zero_nat
  have hr : x ≡ r+W [MOD p] :=
    (hxn.trans (res.of_dvd hw)).trans (by simpa using hstep.symm)
  have a : p ∣ r+W-x := (Nat.modEq_iff_dvd' ordinary).mp hr
  have b : p ∣ Nat.gcd W (y-x) := Nat.dvd_gcd hw hd
  have common := Nat.dvd_gcd a b
  rw [Nat.coprime_iff_gcd_eq_one.mp safe] at common
  exact hp.not_dvd_one common

def NaturalShift (x : Nat) : Prop :=
  ∃ s t : Nat, 1<s ∧ 1<t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ x=Nat.fib s+(Nat.fib t)^2

def HasFamily (n k : Nat) : Prop :=
  ∃ xs : List Nat, xs.length=k ∧ xs.Pairwise (· < ·) ∧
    (∀ x ∈ xs, NaturalShift x ∧ x+3 ≤ n ∧ Odd (n-x)) ∧
    xs.Pairwise (fun x y => (n-x).Coprime (n-y))

end A154258.Pairwise

#print axioms A154258.Pairwise.coprime_residuals
#print axioms A154258.Pairwise.wheel_pair
