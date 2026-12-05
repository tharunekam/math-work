import EisensteinInertPrime
import Mathlib.Data.Nat.Factorization.Basic

namespace W91.EisensteinCarry

private theorem cast_mod_three (n r : ℕ) (h : n % 3 = r) :
    (n : ZMod 3) = (r : ZMod 3) := by
  rw [← ZMod.natCast_mod n 3, h]

/-- A number two modulo three carries an odd-valuation inert prime factor. -/
theorem odd_inert_factor {n : ℕ} (hn : n % 3 = 2) :
    ∃ p a c : ℕ, p.Prime ∧ p % 3 = 2 ∧ ¬p ∣ c ∧ n = p ^ (2*a+1) * c := by
  have hn₀ : n ≠ 0 := by omega
  have hex : ∃ p ∈ n.primeFactors, p % 3 = 2 ∧ n.factorization p % 2 = 1 := by
    by_contra! h
    have hone (p : ℕ) (hp : p ∈ n.primeFactors) :
        (p : ZMod 3) ^ (n.factorization p) = 1 := by
      have hn₃ : ¬3 ∣ n := by omega
      have hp₀ : p % 3 ≠ 0 := by
        intro hz
        exact hn₃ ((Nat.dvd_of_mod_eq_zero hz).trans (Nat.dvd_of_mem_primeFactors hp))
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h2
      · rw [cast_mod_three p 1 h1]
        simp
      · have he : n.factorization p = 2 * (n.factorization p / 2) := by
          have := h p hp h2
          omega
        rw [cast_mod_three p 2 h2, he, pow_mul, show ((2 : ℕ) : ZMod 3)^2 = 1 by decide,
          one_pow]
    have hnprod := Nat.prod_primeFactors_pow_factorization hn₀
    have hcast := congrArg (fun z : ℕ => (z : ZMod 3)) hnprod
    push_cast at hcast
    rw [Finset.prod_eq_one hone, cast_mod_three n 2 hn] at hcast
    exact (by decide : ((2 : ℕ) : ZMod 3) ≠ 1) hcast
  obtain ⟨p, hmem, hmod, hodd⟩ := hex
  have hp := Nat.prime_of_mem_primeFactors hmem
  let a := n.factorization p / 2
  have ha : n.factorization p = 2*a+1 := by dsimp [a]; omega
  have hd : p ^ n.factorization p ∣ n := (hp.pow_dvd_iff_le_factorization hn₀).mpr le_rfl
  obtain ⟨c, hc⟩ := hd
  refine ⟨p, a, c, hp, hmod, ?_, by simpa only [ha] using hc⟩
  intro hpc
  obtain ⟨d, hd⟩ := hpc
  apply Nat.pow_succ_factorization_not_dvd hn₀ hp
  exact ⟨d, by calc
    n = p ^ n.factorization p * c := hc
    _ = p ^ (n.factorization p + 1) * d := by rw [hd, pow_succ]; ring⟩

/-- Multiplication by a number one modulo n preserves the chosen inert obstruction. -/
theorem coprime_block_exclusion (n d : ℕ) (hn : n % 3 = 2) (u v : ℤ) :
    eisenstein u v ≠ ((n * (1+n*d) : ℕ) : ℤ) := by
  obtain ⟨p, a, c, hp, h₂, hc, hnc⟩ := odd_inert_factor hn
  let : Fact p.Prime := ⟨hp⟩
  let b := 1+n*d
  have hpn : p ∣ n := ⟨p^(2*a)*c, by rw [hnc, pow_succ]; ring⟩
  have hb : ¬p ∣ b := by
    intro h
    have hni : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
    have hbi : (p : ℤ) ∣ (1+(n : ℤ)*d) := by exact_mod_cast h
    have hnz := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hni
    have hbz := (ZMod.intCast_zmod_eq_zero_iff_dvd (1+(n : ℤ)*d) p).mpr hbi
    push_cast at hnz hbz
    simp [hnz] at hbz
  have hcb : ¬p ∣ c*b := fun h => (hp.dvd_mul.mp h).elim hc hb
  have hci : ¬(p : ℤ) ∣ ((c*b : ℕ) : ℤ) := by exact_mod_cast hcb
  have hnprod : n*b = p ^ (2*a+1) * (c*b) :=
    (congrArg (fun z => z*b) hnc).trans (Nat.mul_assoc _ _ _)
  intro he
  apply odd_inert_valuation_excludes h₂ ((c*b : ℕ) : ℤ) hci a u v
  calc
    eisenstein u v = ((n*b : ℕ) : ℤ) := he
    _ = (p : ℤ)^(2*a+1) * ((c*b : ℕ) : ℤ) := by exact_mod_cast hnprod

/-- Any common square multiple congruent to one works, so an lcm-square may be used. -/
theorem gap_of_common_multiple (L P : ℕ) (hP : P % 3 = 1)
    (hdvd : ∀ i < L, (3*i+2)^2 ∣ P) :
    ∀ i < L, ∀ u v : ℤ, eisenstein u v ≠ ((P / 3 + i + 1 : ℕ) : ℤ) := by
  intro i hi u v he
  let n := 3*i+2
  have hn : n % 3 = 2 := by dsimp [n]; omega
  obtain ⟨d, hD⟩ := hdvd i hi
  have hP' : 3*(P/3)+1 = P := by omega
  have htarget : 3*(P/3+i+1) = n*(1+n*d) := by
    dsimp [n]
    nlinarith only [hP', hD]
  apply coprime_block_exclusion n d hn (u+v) (2*v-u)
  calc
    eisenstein (u+v) (2*v-u) = 3 * eisenstein u v := by unfold eisenstein; ring
    _ = ((n*(1+n*d) : ℕ) : ℤ) := by rw [he]; exact_mod_cast htarget

/-- Arbitrarily long intervals of positive integers omit every Eisenstein norm. -/
theorem norm_free_intervals (L : ℕ) :
    ∃ B : ℕ, ∀ i < L, ∀ u v : ℤ, eisenstein u v ≠ ((B+i+1 : ℕ) : ℤ) := by
  let P := ∏ i ∈ Finset.range L, (3*i+2)^2
  have hP : (P : ZMod 3) = 1 := by
    dsimp [P]
    push_cast
    apply Finset.prod_eq_one
    intro i _
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
    decide
  have hmod : P % 3 = 1 := by
    have hval := congrArg (fun z : ZMod 3 => z.val) hP
    calc
      P % 3 = (1 : ZMod 3).val := by simpa only [ZMod.val_natCast] using hval
      _ = 1 := by decide
  refine ⟨P/3, gap_of_common_multiple L P hmod ?_⟩
  intro i hi
  exact Finset.dvd_prod_of_mem (fun j => (3*j+2)^2) (Finset.mem_range.mpr hi)

end W91.EisensteinCarry
