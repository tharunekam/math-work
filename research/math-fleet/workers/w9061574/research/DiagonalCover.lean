import Mathlib

namespace Erdos203Work

/-- A single candidate used to cover two complete diagonals of the exponent grid. -/
def m : ℕ := 165952680463

theorem m_coprime : m.Coprime 6 := by decide

theorem power_mod_period {a d T : ℕ} (hp : a ^ T ≡ 1 [MOD d]) (t : ℕ) :
    a ^ t ≡ a ^ (t % T) [MOD d] := by
  have he : a ^ t = a ^ (t % T) * (a ^ T) ^ (t / T) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [he]
  simpa using (Nat.ModEq.refl (a ^ (t % T))).mul (hp.pow (t / T))

private def divisor (i : Fin 16) : ℕ :=
  if i.val % 2 = 0 then 7
  else if i.val % 4 = 1 then 37
  else if i.val % 8 = 3 then 1297
  else if i.val = 7 then 17
  else 98801

private theorem rows : ∀ i : Fin 16,
    1 < divisor i ∧ divisor i ≤ m ∧ 6 ^ 16 ≡ 1 [MOD divisor i] ∧
    divisor i ∣ 6 ^ i.val * (2 * m) + 1 := by decide

private theorem proper {d N : ℕ} (hd : 1 < d) (hN : d < N) (h : d ∣ N) :
    ¬ N.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h with h1 | h2 <;> omega

theorem two_times_six (t : ℕ) : ¬ (6 ^ t * (2 * m) + 1).Prime := by
  let i : Fin 16 := ⟨t % 16, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1, h2, hp, hrow⟩ := rows i
  have he := ((power_mod_period hp t).mul_right (2 * m)).add_right 1
  have hd : divisor i ∣ 6 ^ t * (2 * m) + 1 :=
    (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow
  have hpos : 1 ≤ (6 : ℕ) ^ t := Nat.one_le_pow _ _ (by decide)
  have hm : 0 < m := by decide
  apply proper h1 _ hd
  nlinarith

theorem three_times_six (t : ℕ) : ¬ (6 ^ t * (3 * m) + 1).Prime := by
  have h6 : (6 : ℕ) ≡ 1 [MOD 5] := by decide
  have he : 6 ^ t ≡ 1 [MOD 5] := by simpa using h6.pow t
  have hf := (he.mul_right (3 * m)).add_right 1
  have hd : 5 ∣ 6 ^ t * (3 * m) + 1 :=
    (Nat.ModEq.dvd_iff hf (dvd_refl _)).2 (by decide)
  have hpos : 1 ≤ (6 : ℕ) ^ t := Nat.one_le_pow _ _ (by decide)
  have hm : 5 ≤ m := by decide
  apply proper (by decide : 1 < 5) _ hd
  nlinarith

/-- Every point of each adjacent diagonal uses the same coprime multiplier. -/
theorem both_adjacent_diagonals (t : ℕ) :
    ¬ (2 ^ (t + 1) * 3 ^ t * m + 1).Prime ∧
    ¬ (2 ^ t * 3 ^ (t + 1) * m + 1).Prime := by
  have eq2 : 2 ^ (t + 1) * 3 ^ t * m + 1 = 6 ^ t * (2 * m) + 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow, pow_succ]
    ring
  have eq3 : 2 ^ t * 3 ^ (t + 1) * m + 1 = 6 ^ t * (3 * m) + 1 := by
    rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow, pow_succ]
    ring
  rw [eq2, eq3]
  exact ⟨two_times_six t, three_times_six t⟩


/-- A factor that works uniformly throughout a congruence class of multipliers. -/
def Protected (A m c : ℕ) : Prop :=
  ∃ d : ℕ, 1 < d ∧ d ≤ m ∧ d ∣ A ∧ d ∣ c * m + 1

theorem Protected.nonprime {A m c : ℕ} (h : Protected A m c) (hc : 0 < c) :
    ¬ (c * m + 1).Prime := by
  obtain ⟨d, hd, hm, _, he⟩ := h
  have hle := Nat.mul_le_mul_right m (show 1 ≤ c by omega)
  apply proper hd _ he
  nlinarith

theorem Protected.transfer {A B u v c : ℕ} (h : Protected A u c)
    (hAB : A ∣ B) (huv : u ≤ v) (hv : v ≡ u [MOD A]) : Protected B v c := by
  obtain ⟨d, h1, hdu, hdA, hd⟩ := h
  have hcon := ((Nat.ModEq.of_dvd hdA hv).mul_left c).add_right 1
  exact ⟨d, h1, hdu.trans huv, dvd_trans hdA hAB, (Nat.ModEq.dvd_iff hcon (dvd_refl _)).2 hd⟩

def modulus : ℕ := 16926659444730

private theorem row_modulus : ∀ i : Fin 16, divisor i ∣ modulus := by decide

theorem lower_diagonal_protected (t : ℕ) : Protected modulus m (6 ^ t * 2) := by
  let i : Fin 16 := ⟨t % 16, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1, h2, hp, hrow⟩ := rows i
  have he := ((power_mod_period hp t).mul_right (2 * m)).add_right 1
  refine ⟨divisor i, h1, h2, row_modulus i, ?_⟩
  simpa [Nat.mul_assoc] using (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow

private theorem five_rows : ∀ a b : Fin 4, b.val = (a.val + 1) % 4 →
    5 ∣ 2 ^ a.val * 3 ^ b.val * m + 1 := by decide

theorem quarter_plane_protected (k l : ℕ) (h : l % 4 = (k + 1) % 4) :
    Protected modulus m (2 ^ k * 3 ^ l) := by
  let a : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨l % 4, Nat.mod_lt _ (by decide)⟩
  have hrow := five_rows a b (by dsimp [a,b]; omega)
  have h2 := power_mod_period (a := 2) (d := 5) (T := 4) (by decide) k
  have h3 := power_mod_period (a := 3) (d := 5) (T := 4) (by decide) l
  have he := (((h2.mul h3).mul_right m).add_right 1)
  exact ⟨5, by decide, by decide, by decide, (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow⟩

/-- Any finite collection of positive coefficients can be added while retaining
a prescribed period for the base of a perfect power. -/
theorem finite_extension (D : ℕ) (hD : 0 < D) (cs : List ℕ)
    (A x : ℕ) (hA : 0 < A) (hx : 0 < x) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y B : ℕ, x ≤ y ∧ y ≡ x [MOD A] ∧ A ∣ B ∧ 0 < B ∧
      ∀ c ∈ cs, Protected B (y ^ D) c := by
  induction cs generalizing A x with
  | nil => exact ⟨x, A, le_rfl, Nat.ModEq.refl _, dvd_refl _, hA, by simp⟩
  | cons c cs ih =>
    have hc0 := hc c (by simp)
    let d := c * x ^ D + 1
    let K := A * d
    let z := x + K
    have hd1 : 1 < d := by
      have hpos : 0 < c * x ^ D := Nat.mul_pos hc0 (pow_pos hx _)
      dsimp [d]; omega
    have hK : 0 < K := Nat.mul_pos hA (by omega)
    have hAK : A ∣ K := Nat.dvd_mul_right A d
    have hdK : d ∣ K := Nat.dvd_mul_left d A
    have hzA : z ≡ x [MOD A] := Nat.add_mul_mod_self_left x A d
    have hzd : z ≡ x [MOD d] := Nat.add_mul_mod_self_right x A d
    have hdlt : d ≤ z := by
      have hle := Nat.mul_le_mul_right d (show 1 ≤ A by omega)
      dsimp [z,K]; nlinarith
    have hcon := ((hzd.pow D).mul_left c).add_right 1
    have hp : Protected K (z ^ D) c :=
      ⟨d, hd1, hdlt.trans (Nat.le_self_pow (by omega) z), hdK,
        (Nat.ModEq.dvd_iff hcon (dvd_refl _)).2 (dvd_refl d)⟩
    have hxz : x ≤ z := Nat.le_add_right x K
    obtain ⟨y, B, hzy, hyz, hKB, hB, hcs⟩ :=
      ih K z hK (by omega) (fun t ht => hc t (by simp [ht]))
    refine ⟨y, B, hxz.trans hzy, (Nat.ModEq.of_dvd hAK hyz).trans hzA,
      dvd_trans hAK hKB, hB, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | htail
    · exact hp.transfer hKB (Nat.pow_le_pow_left hzy D) (hyz.pow D)
    · exact hcs _ htail

def seventhSeed : ℕ := 9957769799197

theorem arbitrary_finite_plus_periodic (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ, l % 4 = (k + 1) % 4 → ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) ∧
      (∀ t : ℕ, ¬ (6 ^ t * 2 * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hle, hy, hB, _, hprotected⟩ :=
    finite_extension 7 (by decide) cs modulus seventhSeed (by decide) (by decide) hc
  have hseed : seventhSeed ^ 7 ≡ m [MOD modulus] := by decide
  have hm : y ^ 7 ≡ m [MOD modulus] := (hy.pow 7).trans hseed
  have hmle : m ≤ y ^ 7 := (show m ≤ seventhSeed ^ 7 by decide).trans (Nat.pow_le_pow_left hle 7)
  have hres : y ^ 7 % 6 = 1 := (Nat.ModEq.of_dvd (by decide : 6 ∣ modulus) hm).trans (by decide : m ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hres]
    decide
  exact ⟨y, hcop, fun c h => (hprotected c h).nonprime (hc c h),
    fun k l h => ((quarter_plane_protected k l h).transfer hB hmle hm).nonprime (by positivity),
    fun t => ((lower_diagonal_protected t).transfer hB hmle hm).nonprime (by positivity)⟩


def enlargedModulus : ℕ := 2446025221773956749641352067531010

def middleResidue : ℕ := 1051009078428736115045390774100643

def enlargedSeed : ℕ := 661711193053009455178086077101207

private def middleDivisor (i : Fin 36) : ℕ :=
  if i.val % 3 = 0 then 43
  else if i.val % 6 = 1 then 31
  else if i.val % 12 = 4 then 13
  else if i.val % 12 = 10 then 97
  else if i.val % 9 = 2 then 19
  else if i.val % 9 = 5 then 2467
  else if i.val % 18 = 8 then 46441
  else if i.val = 17 then 73
  else 541

private theorem middle_rows : ∀ i : Fin 36,
    1 < middleDivisor i ∧ middleDivisor i ≤ middleResidue ∧
    middleDivisor i ∣ enlargedModulus ∧ 6 ^ 36 ≡ 1 [MOD middleDivisor i] ∧
    middleDivisor i ∣ 6 ^ i.val * middleResidue + 1 := by decide

theorem middle_diagonal_protected (t : ℕ) : Protected enlargedModulus middleResidue (6 ^ t) := by
  let i : Fin 36 := ⟨t % 36, Nat.mod_lt _ (by decide)⟩
  obtain ⟨h1, h2, hp, hper, hrow⟩ := middle_rows i
  have he := ((power_mod_period hper t).mul_right middleResidue).add_right 1
  exact ⟨middleDivisor i, h1, h2, hp, (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hrow⟩

/-- A quarter of the exponent plane, all three adjacent diagonals, and any
prescribed finite positive coefficients share a single seventh-power multiplier. -/
theorem finite_plus_three_diagonals (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, 2 ≤ y ∧ (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ, l % 4 = (k + 1) % 4 → ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) ∧
      (∀ t : ℕ, ¬ (6 ^ t * 2 * y ^ 7 + 1).Prime) ∧
      (∀ t : ℕ, ¬ (6 ^ t * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hle, hy, hAB, _, hprotected⟩ :=
    finite_extension 7 (by decide) cs enlargedModulus enlargedSeed (by decide) (by decide) hc
  have hlarge : y ^ 7 ≡ middleResidue [MOD enlargedModulus] :=
    (hy.pow 7).trans (by decide : enlargedSeed ^ 7 ≡ middleResidue [MOD enlargedModulus])
  have hle' : middleResidue ≤ y ^ 7 :=
    (show middleResidue ≤ enlargedSeed ^ 7 by decide).trans (Nat.pow_le_pow_left hle 7)
  have hdiv : modulus ∣ enlargedModulus := by decide
  have hsmall : y ^ 7 ≡ m [MOD modulus] :=
    (Nat.ModEq.of_dvd hdiv hlarge).trans (by decide : middleResidue ≡ m [MOD modulus])
  have hle'' : m ≤ y ^ 7 := (show m ≤ middleResidue by decide).trans hle'
  have hres : y ^ 7 % 6 = 1 :=
    (Nat.ModEq.of_dvd (by decide : 6 ∣ modulus) hsmall).trans (by decide : m ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hres]
    decide
  exact ⟨y, (show 2 ≤ enlargedSeed by decide).trans hle, hcop,
    fun c h => (hprotected c h).nonprime (hc c h),
    fun k l h => ((quarter_plane_protected k l h).transfer (dvd_trans hdiv hAB) hle'' hsmall).nonprime (by positivity),
    fun t => ((lower_diagonal_protected t).transfer (dvd_trans hdiv hAB) hle'' hsmall).nonprime (by positivity),
    fun t => ((middle_diagonal_protected t).transfer hAB hle' hlarge).nonprime (by positivity)⟩

end Erdos203Work
