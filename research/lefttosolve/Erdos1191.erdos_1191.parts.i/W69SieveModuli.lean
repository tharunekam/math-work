import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # Positive moduli with an arbitrarily small proportion of units -/

namespace Erdos1191Research

/-- Every bound below the harmonic sum through `N` is exceeded by
`m / φ(m)` for some positive divisor of `N!`. -/
theorem exists_divisor_small_totient (D N : ℕ) (hH : (D : ℝ) < harmonic N) :
    ∃ m ∈ N.factorial.divisors, D * m.totient < m := by
  let F := N.factorial
  have hf : 0 < F := Nat.factorial_pos _
  have inc : Finset.Icc 1 N ⊆ F.divisors := by
    intro d hd
    obtain ⟨hd,hN⟩ := Finset.mem_Icc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hd hN, hf.ne'⟩
  by_contra! bad
  have total : (∑ d ∈ F.divisors, F/d) ≤ D*F := calc
    _ = ∑ d ∈ F.divisors, d := Nat.sum_div_divisors F id
    _ ≤ ∑ d ∈ F.divisors, D * d.totient := Finset.sum_le_sum fun d hd => bad d hd
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_totient]
  have part : (∑ d ∈ Finset.Icc 1 N, F/d) ≤ D*F :=
    (Finset.sum_le_sum_of_subset_of_nonneg inc (fun d _ _ => Nat.zero_le (F/d))).trans total
  have scaled : (F : ℝ) * (harmonic N : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, ((F/d : ℕ) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors (inc hd)), div_eq_mul_inv]
  have upper : (∑ d ∈ Finset.Icc 1 N, ((F/d : ℕ) : ℝ)) ≤ (D : ℝ) * (F : ℝ) := by
    exact_mod_cast part
  rw [← scaled, mul_comm (D : ℝ) (F : ℝ)] at upper
  exact (not_lt_of_ge upper) (mul_lt_mul_of_pos_left hH (by exact_mod_cast hf))

/-- A finite sieve can retain an arbitrarily small fraction of residue classes. -/
theorem exists_small_totient_modulus (D : ℕ) : ∃ m > 0, D * m.totient < m := by
  let y := Real.exp ((D : ℝ) + 1)
  let N := ⌊y⌋₊
  have h := log_le_harmonic_floor y (Real.exp_pos _).le
  have hlog : Real.log y = (D : ℝ) + 1 := Real.log_exp _
  rw [hlog] at h
  have hH : (D : ℝ) < harmonic N := (lt_add_one _).trans_le h
  obtain ⟨m,hm,hs⟩ := exists_divisor_small_totient D N hH
  exact ⟨m, Nat.pos_of_mem_divisors hm, hs⟩

end Erdos1191Research
