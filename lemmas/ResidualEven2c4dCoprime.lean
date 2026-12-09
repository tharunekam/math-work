module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Multiplicity

@[expose] public section
namespace ResidualEven2c4d

/-- An odd prime shared by the exponent and the successor divides the successor twice. -/
theorem sq_dvd_pow_add_one_of_odd_prime {x a p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hpa : p ∣ a) (hpn : p ∣ x^a+1) : p^2 ∣ x^a+1 := by
  obtain ⟨k, rfl⟩ := hpa
  rw [Nat.mul_comm p k, pow_mul] at hpn ⊢
  let y := x^k
  change p ∣ y^p+1 at hpn
  change p^2 ∣ y^p+1
  let : Fact p.Prime := ⟨hp⟩
  have hbase : p ∣ y+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.pow_card] using hh
  have hy : ¬ p ∣ y := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hbase)
  have hLTE := Nat.emultiplicity_pow_add_pow hp ho hbase hy ho
  have h₁ : 1 ≤ emultiplicity p (y+1) :=
    (pow_dvd_iff_le_emultiplicity (k:=1)).mp (by simpa using hbase)
  have h₂ : 1 ≤ emultiplicity p p :=
    (pow_dvd_iff_le_emultiplicity (k:=1)).mp (by simp)
  apply pow_dvd_iff_le_emultiplicity.mpr
  have hsum := add_le_add h₁ h₂
  rw [← hLTE] at hsum
  simpa only [one_pow, one_add_one_eq_two, Nat.cast_ofNat] using hsum

/-- For a positive exponent and an even base, squarefreeness implies coprimality.
An odd exponent suffices for a base of either parity. -/
theorem coprime_pow_add_one_of_squarefree {x a : ℕ} (ha : 0<a)
    (hpar : Even x ∨ Odd a) (hs : Squarefree (x^a+1)) : a.Coprime (x^a+1) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpn
  have hne : p ≠ 2 := by
    rintro rfl
    rcases hpar with hx | hoa
    · have hd : 2 ∣ x^a := hx.two_dvd.trans (dvd_pow_self x ha.ne')
      have hone := (Nat.dvd_add_iff_right hd).mpr hpn
      omega
    · have hmod := Nat.odd_iff.mp hoa
      omega
  have hbad := sq_dvd_pow_add_one_of_odd_prime hp (hp.odd_of_ne_two hne) hpa hpn
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hbad)

theorem coprime_two_pow_add_one {a : ℕ} (ha : 0<a) (hs : Squarefree (2^a+1)) :
    a.Coprime (2^a+1) :=
  coprime_pow_add_one_of_squarefree ha (Or.inl (by decide)) hs

#print axioms sq_dvd_pow_add_one_of_odd_prime
#print axioms coprime_pow_add_one_of_squarefree
#print axioms coprime_two_pow_add_one

end ResidualEven2c4d
