import Mathlib.NumberTheory.FLT.Three
import Mathlib.Data.Nat.Factorization.Basic

namespace BealFiveThree

/-- A natural number whose prime exponents are multiples of three is a cube. -/
private theorem exists_cube_of_exponents {n : ℕ} (hn : n ≠ 0)
    (exponents : ∀ q, 3 ∣ n.factorization q) : ∃ a : ℕ, n = a^3 := by
  classical
  have product (S : Finset ℕ) :
      ∃ a : ℕ, (∏ q ∈ S, q^(n.factorization q)) = a^3 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert q T hq ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := exponents q
      refine ⟨q^b*a, ?_⟩
      rw [Finset.prod_insert hq, ha, hb, mul_pow, ← pow_mul, Nat.mul_comm b 3]
  have fac := Nat.prod_factorization_pow_eq_self hn
  change (∏ q ∈ n.factorization.support, q^(n.factorization q)) = n at fac
  obtain ⟨a, ha⟩ := product n.factorization.support
  exact ⟨a, fac.symm.trans ha⟩

private theorem lift_cube {x : ℤ} {a : ℕ} (h : x.natAbs = a^3) :
    ∃ t : ℤ, x = t^3 := by
  rcases Int.natAbs_eq_iff.mp h with pos | neg
  · exact ⟨a, by exact_mod_cast pos⟩
  · refine ⟨-(a:ℤ), ?_⟩
    push_cast at neg
    calc
      x = -((a:ℤ)^3) := neg
      _ = (-(a:ℤ))^3 := by ring

/-- A global consequence of Fermat's theorem for exponent three. All coordinates are signed. -/
theorem no_two_cube_coordinates {p : ℕ} {X Y Z : ℤ} (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (eqn : X^5 + Y^3 = Z^p) (xc : ∃ a : ℤ, X=a^3) (zc : ∃ b : ℤ, Z=b^3) : False := by
  obtain ⟨a,rfl⟩ := xc
  obtain ⟨b,rfl⟩ := zc
  have ha : a ≠ 0 := by intro h; simp [h] at hx
  have hb : b ≠ 0 := by intro h; simp [h] at hz
  have equality : (a^5)^3 + Y^3 = (b^p)^3 := by
    have left : (a^3)^5 = (a^5)^3 := by ring
    have right : (b^3)^p = (b^p)^3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 p]
    simpa only [left,right] using eqn
  exact (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree) (a^5) Y (b^p)
    (pow_ne_zero _ ha) hy (pow_ne_zero _ hb) equality

private theorem exponents_of_coprime_left {a b : ℕ} (cop : a.Coprime b)
    (h : ∀ q : ℕ, q.Prime → 3 ∣ (a*b).factorization q) :
    ∀ q, 3 ∣ a.factorization q := by
  intro q
  by_cases zero : a.factorization q = 0
  · simp [zero]
  · have mem : q ∈ a.primeFactorsList :=
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (Finsupp.mem_support_iff.mpr zero)
    rw [← Nat.factorization_eq_of_coprime_left cop mem]
    exact h q (Nat.prime_of_mem_primeFactorsList mem)

/-- There is a prime of the product |XZ| with valuation nonzero modulo three.
This constraint uses the integer equation and the coprimality of X and Z. -/
theorem exists_nontriple_valuation {p : ℕ} {X Y Z : ℤ} (hx : X ≠ 0) (hy : Y ≠ 0) (hz : Z ≠ 0)
    (cop : X.natAbs.Coprime Z.natAbs) (eqn : X^5 + Y^3 = Z^p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ X.natAbs * Z.natAbs ∧
      ¬ 3 ∣ (X.natAbs * Z.natAbs).factorization q := by
  by_contra! avoid
  have all (q : ℕ) (hq : q.Prime) : 3 ∣ (X.natAbs * Z.natAbs).factorization q := by
    by_cases dvd : q ∣ X.natAbs*Z.natAbs
    · exact avoid q hq dvd
    · simp [Nat.factorization_eq_zero_of_not_dvd dvd]
  obtain ⟨a,ha⟩ := exists_cube_of_exponents (Int.natAbs_ne_zero.mpr hx) (exponents_of_coprime_left cop all)
  have symm : ∀ q : ℕ, q.Prime → 3 ∣ (Z.natAbs * X.natAbs).factorization q := by simpa only [Nat.mul_comm Z.natAbs X.natAbs] using all
  obtain ⟨b,hb⟩ := exists_cube_of_exponents (Int.natAbs_ne_zero.mpr hz) (exponents_of_coprime_left cop.symm symm)
  exact no_two_cube_coordinates hx hy hz eqn (lift_cube ha) (lift_cube hb)

#print axioms no_two_cube_coordinates
#print axioms exists_nontriple_valuation
end BealFiveThree
