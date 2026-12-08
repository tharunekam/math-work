import Init

namespace PrimitiveSelector

/-- A natural prime, specified by its positive divisors. -/
def PrimeByDivisors (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem existsPrimeDivisor (m : Nat) (hm : 1 < m) :
    ∃ p, PrimeByDivisors p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : PrimeByDivisors m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have witness : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun different =>
            none ⟨d, hd, one, different⟩)
      obtain ⟨d, hd, hn, hne⟩ := witness
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hzero : d ≠ 0 := by
        intro h
        subst d
        simp at hd
        omega
      obtain ⟨p, prime, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, prime, Nat.dvd_trans hpd hd⟩

private theorem primeDvdMul {p a b : Nat} (prime : PrimeByDivisors p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  obtain ⟨r, s, hra, hsb, hrs⟩ := Nat.dvd_mul.mp h
  have rDiv : r ∣ p := ⟨s, hrs.symm⟩
  rcases prime.2 r rDiv with hr | hr
  · subst r
    simp at hrs
    exact Or.inr (hrs ▸ hsb)
  · exact Or.inl (hr ▸ hra)

private theorem primeDvdPow {p a : Nat} (prime : PrimeByDivisors p) (e : Nat)
    (h : p ∣ a ^ e) : p ∣ a := by
  induction e with
  | zero =>
    have hle := Nat.le_of_dvd (by decide : 0 < 1) (by simpa using h : p ∣ 1)
    have hgt := prime.1
    omega
  | succ e ih =>
    rw [Nat.pow_succ] at h
    exact (primeDvdMul prime h).elim ih id

private theorem splitPower (p m : Nat) (hp : 1 < p) (hm : 0 < m) :
    ∃ e t : Nat, m = p ^ e * t ∧ ¬ p ∣ t := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hd : p ∣ m
    · obtain ⟨z, hz⟩ := hd
      have hzpos : 0 < z := by
        by_cases zero : z = 0
        · simp [zero] at hz
          omega
        · omega
      have hlt : z < m := by
        simpa only [hz, Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp hzpos
      obtain ⟨e, t, h, ht⟩ := ih z hlt hzpos
      exact ⟨e + 1, t, by rw [hz, h, Nat.pow_succ]; ac_rfl, ht⟩
    · exact ⟨0, m, by simp, hd⟩

private theorem mulModFour {a b : Nat} (h : (a * b) % 4 = 3) :
    (a % 4 = 3 ∧ b % 4 = 1) ∨ (a % 4 = 1 ∧ b % 4 = 3) := by
  have casesFour (z : Nat) : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rw [Nat.mul_mod] at h
  rcases casesFour a with ha | ha | ha | ha <;>
    rcases casesFour b with hb | hb | hb | hb <;> simp_all

private theorem squareNotThree (a : Nat) : a ^ 2 % 4 ≠ 3 := by
  intro h
  rw [Nat.pow_succ, Nat.pow_one] at h
  rcases mulModFour h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega

/-- Every number congruent to three modulo four has a prime factor of the same
residue with exact odd exponent. The final cofactor is indivisible by that prime. -/
theorem existsOddInertFactor (m : Nat) (hm : m % 4 = 3) :
    ∃ q, PrimeByDivisors q ∧ q % 4 = 3 ∧
      ∃ k u : Nat, m = q ^ (2 * k + 1) * u ∧ ¬ q ∣ u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨p, hp, hpm⟩ := existsPrimeDivisor m (by omega)
    obtain ⟨e, t, fac, unit⟩ := splitPower p m hp.1 (by omega)
    have epos : 0 < e := by
      by_cases zero : e = 0
      · simp [zero] at fac
        exact False.elim (unit (fac ▸ hpm))
      · omega
    have tpos : 0 < t := by
      by_cases zero : t = 0
      · simp [zero] at fac
        omega
      · omega
    have tlt : t < m := by
      have hdiv : p ∣ p ^ e := by
        cases e with
        | zero => omega
        | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      have hpow := Nat.le_of_dvd (Nat.pow_pos (by have := hp.1; omega)) hdiv
      have one : 1 < p ^ e := Nat.lt_of_lt_of_le hp.1 hpow
      simpa only [fac, Nat.one_mul] using Nat.mul_lt_mul_of_pos_right one tpos
    have hprod : (p ^ e * t) % 4 = 3 := fac ▸ hm
    rcases mulModFour hprod with ⟨hpow, _⟩ | ⟨_, ht⟩
    · let k := e / 2
      have evenWrong : e ≠ k * 2 := by
        intro he
        rw [he, Nat.pow_mul] at hpow
        exact squareNotThree (p ^ k) hpow
      have he : e = 2 * k + 1 := by dsimp [k] at *; omega
      have hthree : p % 4 = 3 := by
        have he' : e = k * 2 + 1 := by omega
        rw [he', Nat.pow_succ, Nat.pow_mul] at hpow
        rcases mulModFour hpow with ⟨hs, _⟩ | ⟨_, hp'⟩
        · exact False.elim (squareNotThree _ hs)
        · exact hp'
      exact ⟨p, hp, hthree, k, t, by simpa [he] using fac, unit⟩
    · obtain ⟨q, hq, hthree, k, u, tfac, unitu⟩ := ih t tlt ht
      have hqt : q ∣ t := by
        rw [tfac, Nat.pow_succ]
        exact Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _)
      have hqp : ¬ q ∣ p := by
        intro div
        rcases hp.2 q div with one | eq
        · have := hq.1
          omega
        · exact unit (eq ▸ hqt)
      refine ⟨q, hq, hthree, k, p ^ e * u, ?_, ?_⟩
      · rw [fac, tfac]
        ac_rfl
      · intro div
        rcases primeDvdMul hq div with h | h
        · exact hqp (primeDvdPow hq e h)
        · exact unitu h

/-- The geometric sum with p terms used for a prime-chain edge. -/
def fiveSum : Nat → Nat
  | 0 => 0
  | p + 1 => 5 * fiveSum p + 1

theorem fiveSum_mod_four (p : Nat) : fiveSum p % 4 = p % 4 := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [fiveSum]; omega

theorem fiveSum_identity (p : Nat) : 4 * fiveSum p + 1 = 5 ^ p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [fiveSum, Nat.pow_succ, ← ih]; omega

theorem fiveSum_hasOddInertFactor {p : Nat} (h : p % 4 = 3) :
    ∃ q, PrimeByDivisors q ∧ q % 4 = 3 ∧
      ∃ k u : Nat, fiveSum p = q ^ (2 * k + 1) * u ∧ ¬ q ∣ u :=
  existsOddInertFactor (fiveSum p) ((fiveSum_mod_four p).trans h)

end PrimitiveSelector
