import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-! Representation of coprime residues by steps from nearby centers in twice an odd period. -/

namespace Fleet687.ReducedCenters

open Nat

private theorem remainder_one_of_coprime_two {n : ℕ} (cop : n.Coprime 2) : n % 2 = 1 := by
  by_contra wrong
  have even : n % 2 = 0 := by omega
  have one := cop.gcd_eq_one
  have eqn : n.gcd 2 = (n % 2).gcd 2 := (Nat.gcd_comm n 2).trans (Nat.gcd_rec 2 n)
  rw [eqn, even, Nat.gcd_zero_left] at one
  omega

private theorem gcd_two_of_even {h c : ℕ} (even : 2 ∣ c) (cop : c.Coprime h) :
    (2 * h).gcd c = 2 := by
  obtain ⟨k, rfl⟩ := even
  have factor : k ∣ 2 * k := ⟨2, Nat.mul_comm _ _⟩
  have common : k.Coprime h := Nat.Coprime.of_dvd_left factor cop
  rw [Nat.gcd_mul_left, common.symm.gcd_eq_one, Nat.mul_one]

/-- For a modulus twice an odd number, every reduced residue in one full period
is a single half-period step from a center with greatest common divisor exactly two. -/
theorem unit_has_gcd_two_center {h n : ℕ} (odd : Nat.Coprime 2 h)
    (within : n ≤ 2 * h) (unit : n.Coprime (2 * h)) :
    ∃ c ≤ 2 * h, (2 * h).gcd c = 2 ∧ (c + h = n ∨ c - h = n) := by
  obtain ⟨un, uh⟩ := Nat.coprime_mul_iff_right.mp unit
  have hn := remainder_one_of_coprime_two un
  have hh := remainder_one_of_coprime_two odd.symm
  by_cases low : n ≤ h
  · have even : 2 ∣ n + h := Nat.dvd_of_mod_eq_zero (by omega)
    have safe : (n + h).Coprime h :=
      (Nat.add_coprime_iff_left (dvd_refl h)).mpr uh
    exact ⟨n + h, by omega, gcd_two_of_even even safe, Or.inr (by omega)⟩
  · have even : 2 ∣ n - h := Nat.dvd_of_mod_eq_zero (by omega)
    have shifted : (n - h + h).Coprime h := by
      rwa [show n - h + h = n by omega]
    have safe : (n - h).Coprime h :=
      (Nat.add_coprime_iff_left (dvd_refl h)).mp shifted
    exact ⟨n - h, by omega, gcd_two_of_even even safe, Or.inl (by omega)⟩

/-- Realize every reduced residue by an actual center-step term from the
canonical Erdős 687(iii) R4 hypothesis. -/
theorem primorial_unit_is_center_step {x n : ℕ} (hx : 2 ≤ x)
    (within : n ≤ primorial x) (unit : n.Coprime (primorial x)) :
    ∃ c ≤ primorial x, (primorial x).gcd c = 2 ∧
      (c + primorial x / (primorial x).gcd c = n ∨
       c - primorial x / (primorial x).gcd c = n) := by
  obtain ⟨h, factor⟩ := Nat.prime_two.dvd_primorial_iff.mpr hx
  have squarefreeWheel := squarefree_primorial x
  rw [factor] at squarefreeWheel within unit ⊢
  obtain ⟨c, cap, common, positions⟩ :=
    unit_has_gcd_two_center (Nat.coprime_of_squarefree_mul squarefreeWheel) within unit
  refine ⟨c, cap, common, ?_⟩
  rwa [common, show 2 * h / 2 = h by omega]

/-- When the interval lies in the period, excluding all center steps in R4
already excludes every coprime site in that interval. -/
theorem no_unit_of_avoiding_center_steps {x b y : ℕ} (hx : 2 ≤ x)
    (within : b + y ≤ primorial x)
    (avoid : ∀ c ≤ primorial x,
      (b < c + primorial x / (primorial x).gcd c →
        b + y < c + primorial x / (primorial x).gcd c) ∧
      (b < c - primorial x / (primorial x).gcd c →
        b + y < c - primorial x / (primorial x).gcd c)) :
    ¬ ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime (primorial x) := by
  rintro ⟨m, hm, good⟩
  obtain ⟨positive, bound⟩ := Finset.mem_Icc.mp hm
  obtain ⟨c, cap, _, left | right⟩ :=
    primorial_unit_is_center_step hx (by omega : b + m ≤ primorial x) good
  · obtain ⟨skip, _⟩ := avoid c cap
    rw [left] at skip
    exact (Nat.not_lt_of_ge (by omega)) (skip (by omega))
  · obtain ⟨_, skip⟩ := avoid c cap
    rw [right] at skip
    exact (Nat.not_lt_of_ge (by omega)) (skip (by omega))

end Fleet687.ReducedCenters

#print axioms Fleet687.ReducedCenters.unit_has_gcd_two_center
#print axioms Fleet687.ReducedCenters.primorial_unit_is_center_step
#print axioms Fleet687.ReducedCenters.no_unit_of_avoiding_center_steps
