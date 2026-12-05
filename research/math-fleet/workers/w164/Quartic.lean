import Mathlib

namespace Nagell164

private theorem coprime_square_factor {a b c : ℕ} (hg : a.Coprime b)
    (h : a * b = c ^ 2) : ∃ A : ℕ, a = A ^ 2 := by
  have hu : IsUnit (Nat.gcd a b) := by rw [hg.gcd_eq_one]; exact isUnit_one
  exact exists_eq_pow_of_mul_eq_pow hu h

private theorem three_square_right {a b c : ℕ} (hg : a.Coprime b)
    (h : a * b = 3 * c ^ 2) (hd : 3 ∣ b) :
    ∃ A B : ℕ, a = A ^ 2 ∧ b = 3 * B ^ 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hg' : a.Coprime k := hg.of_dvd_right (dvd_mul_left k 3)
  have eq : a * k = c ^ 2 := by nlinarith [h]
  obtain ⟨A, ha⟩ := coprime_square_factor hg' eq
  obtain ⟨B, hb⟩ := coprime_square_factor hg'.symm (by rwa [mul_comm])
  exact ⟨A, B, ha, by rw [hb]⟩

private theorem odd_coprime_of_common_dvd_eight {a b : ℕ} (ha : Odd a)
    (h : ∀ p : ℕ, p ∣ a → p ∣ b → p ∣ 8) : a.Coprime b := by
  by_contra H
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by exact h p hpa hpb)
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with he | he
  · exact hp.ne_one he
  · obtain ⟨k, hk⟩ := ha
    subst p
    omega

set_option maxHeartbeats 2000000 in
/-- Zhu Hui-lin, J. Xiamen University 47 (2008), Lemma 1, p. 465.
A fourth power in the gap produces coprime square factors in two stages. -/
theorem gap_fourth_of_descent
    (descent : ∀ {A B : ℤ}, 0 < A → 0 < B → Odd A → Odd B →
      9 * (A ^ 2 - B ^ 2) ^ 2 = 8 * (A ^ 4 - 1) → A = 1 ∧ B = 1)
    {s y : ℕ} (h : 3 * s ^ 2 + 3 * s + 1 = y ^ 4) : s = 0 := by
  have hy : 0 < y := by by_contra! hh; interval_cases y; simp_all
  let a := 2 * y ^ 2 - 1
  let b := 2 * y ^ 2 + 1
  have hhpos : 0 < y ^ 2 := by positivity
  have hay : a + 1 = 2 * y ^ 2 := by dsimp [a]; omega
  have hba : b = a + 2 := by dsimp [b]; omega
  have hao : Odd a := ⟨y ^ 2 - 1, by omega⟩
  have hab : a.Coprime b := by
    apply odd_coprime_of_common_dvd_eight hao
    intro p hpa hpb
    have hd : p ∣ b - a := Nat.dvd_sub hpb hpa
    have h2 : p ∣ 2 := by simpa [hba] using hd
    exact h2.trans (by decide)
  have hprod : a * b = 3 * (2 * s + 1) ^ 2 := by
    dsimp only [b]
    nlinarith only [congrArg (fun t : ℕ => t * (2 * y ^ 2 + 1)) hay, h]
  have hb3 : 3 ∣ b := by
    have h3 : 3 ∣ a * b := ⟨(2 * s + 1) ^ 2, hprod⟩
    rcases Nat.prime_three.dvd_mul.mp h3 with hd | hd
    · exfalso
      have hy3 := congrArg (fun t : ℕ => t % 3) hay
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd] at hy3
      have red : 2 * y ^ 2 % 3 = 0 ∨ 2 * y ^ 2 % 3 = 2 := by
        have hyrem := Nat.mod_lt y (by decide : 0 < 3)
        rw [Nat.mul_mod, Nat.pow_mod y 2 3]
        interval_cases y % 3 <;> decide
      omega
    · exact hd
  obtain ⟨u, v, hu, hv⟩ := three_square_right hab hprod hb3
  have hu1 : u ^ 2 + 1 = 2 * y ^ 2 := hu ▸ hay
  have huodd : Odd u := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (hu ▸ hao)
  have hule : u < 2 * y := by
    by_contra! too_large
    nlinarith only [hu1, Nat.pow_le_pow_left too_large 2, Nat.zero_le (y ^ 2)]
  let l := 2 * y - u
  let r := 2 * y + u
  have hly : l + u = 2 * y := by dsimp [l]; omega
  have hsum : l + r = 4 * y := by dsimp [r]; omega
  have hdiff : l + 2 * u = r := by dsimp [r]; omega
  have hlpos : 0 < l := by omega
  have hrpos : 0 < r := by omega
  have hlo : Odd l := by obtain ⟨k, hk⟩ := huodd; exact ⟨y-k-1, by omega⟩
  have hro : Odd r := by obtain ⟨k, hk⟩ := huodd; exact ⟨y+k, by omega⟩
  have hrel : l ^ 2 + r ^ 2 + 8 = 6 * l * r := by
    nlinarith only [hu1, congrArg (fun t : ℕ => t ^ 2) hsum, congrArg (fun t : ℕ => t ^ 2) hdiff,
      congrArg (fun t : ℕ => t * r) hdiff, congrArg (fun t : ℕ => t * l) hdiff]
  have hcop : l.Coprime r := by
    apply odd_coprime_of_common_dvd_eight hlo
    intro p hp hq
    have hpows : p ∣ l ^ 2 + r ^ 2 := dvd_add (hp.trans (dvd_pow_self l (by decide)))
      (hq.trans (dvd_pow_self r (by decide)))
    have htot : p ∣ l ^ 2 + r ^ 2 + 8 := hrel ▸ (hp.trans (by use 6 * r; ring))
    exact (Nat.dvd_add_iff_right hpows).mpr htot
  have hlr : l * r = 3 * v ^ 2 := by
    change 2 * y ^ 2 + 1 = 3 * v ^ 2 at hv
    dsimp only [r]
    nlinarith only [congrArg (fun t : ℕ => t * (2 * y + u)) hly, hu1, hv]
  have h3 : 3 ∣ l * r := ⟨v ^ 2, hlr⟩
  obtain ⟨A, B, he⟩ : ∃ A B : ℕ,
      (l = A ^ 2 ∧ r = 3 * B ^ 2) ∨ (r = A ^ 2 ∧ l = 3 * B ^ 2) := by
    rcases Nat.prime_three.dvd_mul.mp h3 with hl | hr
    · obtain ⟨A,B,hA,hB⟩ := three_square_right hcop.symm (by rwa [mul_comm]) hl
      exact ⟨A, B, Or.inr ⟨hA, hB⟩⟩
    · obtain ⟨A,B,hA,hB⟩ := three_square_right hcop hlr hr
      exact ⟨A, B, Or.inl ⟨hA, hB⟩⟩
  have finish (x z : ℕ) (hx : 0 < x) (hz : 0 < z) (hxo : Odd x) (hzo : Odd z)
      (ex : x = A ^ 2) (ez : z = 3 * B ^ 2)
      (eq : x ^ 2 + z ^ 2 + 8 = 6 * x * z) (sum : x + z = 4 * y) : s = 0 := by
    have hA : 0 < A := by by_contra! h0; interval_cases A; simp_all
    have hB : 0 < B := by by_contra! h0; interval_cases B; simp_all
    have hAo : Odd A := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (ex ▸ hxo)
    have hBo : Odd B := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_mul.mp (ez ▸ hzo)).2
    rw [ex, ez] at eq sum
    have eqZ := eq
    zify at eqZ
    have hZ : 9 * ((A:ℤ) ^ 2 - (B:ℤ) ^ 2) ^ 2 = 8 * ((A:ℤ) ^ 4 - 1) := by
      linear_combination eqZ
    obtain ⟨hA1,hB1⟩ := descent (A := (A:ℤ)) (B := (B:ℤ)) (by exact_mod_cast hA)
      (by exact_mod_cast hB) (by exact_mod_cast hAo) (by exact_mod_cast hBo) hZ
    have aa : A = 1 := by exact_mod_cast hA1
    have bb : B = 1 := by exact_mod_cast hB1
    rw [aa, bb] at sum
    have yy : y = 1 := by omega
    rw [yy] at h
    omega
  rcases he with ⟨ex,ez⟩ | ⟨ex,ez⟩
  · exact finish l r hlpos hrpos hlo hro ex ez hrel hsum
  · exact finish r l hrpos hlpos hro hlo ex ez (by nlinarith only [hrel]) (by omega)

/-- The only fourth power of the form 3s²+3s+1 has s = 0. -/
theorem gap_fourth {s y : ℕ} (h : 3 * s ^ 2 + 3 * s + 1 = y ^ 4) : s = 0 :=
  gap_fourth_of_descent zhu_descent h

end Nagell164
