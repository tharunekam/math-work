import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
A sharper path potential at primes congruent to two modulo three.
The ordinary prime-successor edge bound doubles; its first possible prime
parent is at least four times the child minus one in this residue class.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace SevenModThreePotential

def baseWeight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def threeWeight (q : ℕ) : ℚ := 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1)

def weight (q : ℕ) : ℚ := if q % 3 = 2 then threeWeight q else baseWeight q

theorem threeWeight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem one_add_le_threeWeight {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have he : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
  rw [he]
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_le_baseWeight {q : ℕ} (hq : 2 ≤ q) :
    threeWeight q ≤ baseWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight baseWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    threeWeight b ≤ threeWeight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem four_mul_le_of_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : c % 3 = 2) (hd : c ∣ p + 1) :
    4 * c ≤ p + 1 := by
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have hcop : Nat.Coprime 2 c :=
    (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have hdiv : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hc5 : 5 ≤ c := by
    have := hc.two_le
    omega
  have htwo_le := two_mul_le hc hc2 hp hp2 hd
  have hp3 : p ≠ 3 := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp [he] at hk
  have hk1 : k ≠ 1 := by
    intro he
    have heq : p + 1 = 2 * c := by simpa [he] using hk
    have hthree : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hthree).symm
  have hk2 : 2 ≤ k := by omega
  calc
    4 * c = (2 * c) * 2 := by omega
    _ ≤ (2 * c) * k := Nat.mul_le_mul_left _ hk2
    _ = p + 1 := hk.symm

theorem threeWeight_step {c p : ℕ} (hc : 2 ≤ c) (hpc : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * baseWeight p ≤ threeWeight c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpc' : 4 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hpc
  have hden : 0 < (p : ℚ) - 1 := by linarith
  have hc0 : 0 < (c : ℚ) := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by field_simp
  unfold baseWeight threeWeight
  rw [he, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hc0 hden) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ baseWeight q := by
  unfold weight
  split_ifs
  · exact ⟨one_add_le_threeWeight hq, threeWeight_le_baseWeight hq⟩
  · exact ⟨one_add_le_B hq, le_rfl⟩

theorem weight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have hnn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(weight_bounds hq).1]

theorem weight_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hnn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left (weight_bounds hp.two_le).2 hnn).trans ?_
  unfold weight
  split_ifs with hmod
  · exact threeWeight_step hc.two_le (four_mul_le_of_mod_three hc hc2 hp hp2 hmod hd)
  · exact B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd)

theorem weight_eq_three_of_dvd {q : ℕ} (h : 3 ∣ q + 1) :
    weight q = threeWeight q := by
  have hmod : q % 3 = 2 := by omega
  simp only [weight, hmod, if_true]

end SevenModThreePotential
