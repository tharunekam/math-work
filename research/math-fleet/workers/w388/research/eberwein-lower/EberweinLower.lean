import FormalConjectures.ErdosProblems.«687»
import Erdos1139Cover

/-!
# The canonical primorial covering height exceeds every fixed linear multiple

The covering construction is Logan Eberwein's `eventually_cover_residues` from the
published formalization of Erdős 1139 (tag `1139-v2.0`). It uses OpenAI's formal
long-prime-gap work. We identify the modular witnesses with the exact registered
definition of `Green46.IsCoveredByResidues` and bound its natural supremum below.
Ford, Green, Konyagin, Maynard and Tao proved a stronger quantitative lower bound.
-/

namespace W388EberweinLower

open Filter

/-- Eberwein's residues cover this entire interval using primes at most the original cutoff. -/
theorem eventually_covered (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, Green46.IsCoveredByResidues n (m * n) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  filter_upwards [(Erdos1139Cover.eventually_cover_residues (m : ℝ) 1 hmR
    (by norm_num)).natCast_atTop] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmn : (n : ℝ) ≤ m * (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_right hmR hn0
  have hlo : (n : ℝ) / 4 ≤ ((m * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    linarith
  have hhi : ((m * n : ℕ) : ℝ) ≤ 3 * m * (n : ℝ) := by
    rw [Nat.cast_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hn0]
  obtain ⟨a, ha, hh, _⟩ := hn (m * n) hlo hhi
  simp only [Nat.floor_natCast] at ha hh
  refine ⟨a, fun j hj => ?_⟩
  obtain ⟨p, hp, hjp⟩ := hh j hj
  obtain ⟨hpn, hprime⟩ := Nat.mem_primesLE.mp hp
  refine ⟨p, hpn, hprime, ?_⟩
  change j % p = a p % p
  rwa [Nat.mod_eq_of_lt (ha p hp)]

/-- This is a lower bound on the actual natural-valued supremum. -/
theorem eventually_multiple_le_Y (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, m * n ≤ Erdos687.Y n := by
  filter_upwards [eventually_covered m hm] with n hn
  unfold Erdos687.Y
  exact le_csSup ⟨primorial n, fun _ hy =>
    (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩ hn

/-- The genuine ratio tends to infinity along all natural cutoffs. -/
theorem Y_div_tendsto : Tendsto (fun n : ℕ => (Erdos687.Y n : ℝ) / n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max b 1)
  have hmb : b ≤ (m : ℝ) := (le_max_left b 1).trans hm.le
  have hmR : (1 : ℝ) ≤ m := (le_max_right b 1).trans hm.le
  have hmN : 1 ≤ m := by exact_mod_cast hmR
  filter_upwards [eventually_multiple_le_Y m hmN, eventually_ge_atTop (1 : ℕ)] with n hY hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact hmb.trans ((le_div_iff₀ hnpos).2 (by exact_mod_cast hY))

#print axioms eventually_covered
#print axioms eventually_multiple_le_Y
#print axioms Y_div_tendsto

end W388EberweinLower
