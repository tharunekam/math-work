import OMAStatements.S_mse_3336724
import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.Basic

namespace MathFleet.W864

private theorem product_mod_one (p : ℕ) (L : List ℕ)
    (h : ∀ q ∈ L, q ≡ 1 [MOD p]) : L.prod ≡ 1 [MOD p] := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    have hq := h q (by simp)
    have hL := ih (fun r hr => h r (List.mem_cons_of_mem q hr))
    simpa only [List.prod_cons, one_mul] using hq.mul hL

/-- Every odd prime divisor of the modulus must be one modulo the base prime. -/
private theorem local_prime_mod_one (p a q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (h : 3 ^ ((p ^ a) ^ 4) ≡ 1 [MOD q]) : q ≡ 1 [MOD p] := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpow : (3 : ZMod q) ^ ((p ^ a) ^ 4) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ q).2 h
  have he : 0 < (p ^ a) ^ 4 := by
    have hpos : 0 < p := hp.pos
    positivity
  have hthree : (3 : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow he.ne'] at hpow
    exact zero_ne_one hpow
  have horder : orderOf (3 : ZMod q) ∣ p ^ (a * 4) := by
    rw [pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mpr hpow
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp horder
  have hjpos : j ≠ 0 := by
    intro hj0
    have ho : orderOf (3 : ZMod q) = 1 := by simpa [hj0] using hj
    have h31 : (3 : ℕ) ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff 3 1 q).mp (by simpa using orderOf_eq_one_iff.mp ho)
    have hd : q ∣ 2 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3)).mp h31.symm
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) hd
    have hlarge := hq.two_le
    omega
  have hdiv : p ∣ orderOf (3 : ZMod q) := by
    obtain _ | j := j
    · exact (hjpos rfl).elim
    · rw [hj, pow_succ]
      exact ⟨p ^ j, Nat.mul_comm _ _⟩
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    (dvd_trans hdiv (ZMod.orderOf_dvd_card_sub_one hthree))).symm

/-- No positive power of an odd prime can produce the required congruence. -/
theorem odd_prime_power_excluded (p a : ℕ) (hp : p.Prime) (hodd : Odd p) (ha : 0 < a) :
    ¬ (3 ^ ((p ^ a) ^ 4) ≡ 1 [MOD (p ^ a) ^ 4 + 1]) := by
  intro h
  have hkodd : Odd (p ^ a) := hodd.pow
  obtain ⟨v, hv⟩ := hkodd
  let w := 4 * v ^ 4 + 8 * v ^ 3 + 6 * v ^ 2 + 2 * v
  let M := 2 * w + 1
  have hN : (p ^ a) ^ 4 + 1 = 2 * M := by
    rw [hv]
    dsimp [M, w]
    ring
  have hMpos : 0 < M := by dsimp [M]; omega
  have hhalf : M ∣ (p ^ a) ^ 4 + 1 := ⟨2, by rw [hN, Nat.mul_comm]⟩
  have hM : M ≡ 1 [MOD p] := by
    have hlist := product_mod_one p M.primeFactorsList (by
      intro q hqmem
      have hq := Nat.prime_of_mem_primeFactorsList hqmem
      have hqM := Nat.dvd_of_mem_primeFactorsList hqmem
      have hq2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨j, hj⟩ := hqM
        dsimp [M] at hj
        omega
      exact local_prime_mod_one p a q hp hq hq2
        (Nat.ModEq.of_dvd (dvd_trans hqM hhalf) h))
    simpa only [Nat.prod_primeFactorsList hMpos.ne'] using hlist
  have hpdiv : p ∣ p ^ a := by
    obtain _ | a := a
    · omega
    · exact ⟨p ^ a, by rw [pow_succ, Nat.mul_comm]⟩
  have hzero : (p ^ a) ^ 4 ≡ 0 [MOD p] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨u, hu⟩ := hpdiv
    exact ⟨p ^ 3 * u ^ 4, by rw [hu]; ring⟩
  have hone : (p ^ a) ^ 4 + 1 ≡ 1 [MOD p] := by
    simpa only [zero_add] using hzero.add (Nat.ModEq.refl 1)
  have htwo : 2 * M ≡ 2 [MOD p] := by
    simpa only [mul_one] using (Nat.ModEq.refl 2).mul hM
  rw [hN] at hone
  have hp1 : p ∣ 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp (hone.symm.trans htwo)
  have hple := Nat.le_of_dvd (by decide : 0 < 1) hp1
  have hplt := hp.two_le
  omega

end MathFleet.W864
