import Mathlib

namespace W9061570.CompositeWindows

theorem euler_multiple {B m step : ℕ} (hB : 1 < B) (hm : 0 < m)
    (hstep : 0 < step) (hc : B.Coprime m) :
    ∃ H z : ℕ, 0 < H ∧ step ∣ H ∧ 0 < z ∧ B ^ H = 1 + m * z := by
  let H := m.totient * step
  have hH : 0 < H := Nat.mul_pos (Nat.totient_pos.mpr hm) hstep
  have hmod : B ^ H ≡ 1 [MOD m] := by
    simpa only [H, pow_mul, one_pow] using (Nat.ModEq.pow_totient hc).pow step
  have hlarge : 1 < B ^ H := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hH.ne'
    rw [hk, pow_succ]
    have hle : 1 ≤ B ^ k := pow_pos (by omega : 0 < B) k
    exact hB.trans_le (by simpa using Nat.mul_le_mul_right B hle)
  obtain ⟨z, hz⟩ := hmod.symm.dvd'
  have hpos : 0 < z := by
    by_contra! hn
    have he : z = 0 := by omega
    rw [he, Nat.mul_zero] at hz
    omega
  exact ⟨H, z, hH, ⟨m.totient, Nat.mul_comm _ _⟩, hpos, by omega⟩

theorem quotient_shift {A B D n H s z : ℕ} {Q : ℕ → ℕ}
    (hD : 0 < D) (hf : ∀ i, D * Q i = A * B ^ i + 1)
    (hpow : B ^ H = 1 + D * s * z) :
    Q (n + H) = Q n + A * B ^ n * s * z := by
  apply Nat.eq_of_mul_eq_mul_left hD
  calc
    D * Q (n + H) = (A * B ^ n + 1) + D * (A * B ^ n * s * z) := by
      rw [hf (n + H), pow_add, hpow]
      ring
    _ = D * (Q n + A * B ^ n * s * z) := by rw [Nat.mul_add, hf n]

theorem base_coprime {A B D n : ℕ} {Q : ℕ → ℕ} (hn : 0 < n)
    (hf : ∀ i, D * Q i = A * B ^ i + 1) : B.Coprime (D * Q n) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hf n, hk, pow_succ]
  have div : B ∣ A * (B ^ k * B) := ⟨A * B ^ k, by ring⟩
  exact (Nat.coprime_add_iff_right div).mpr (by simp)

theorem prime_on_refinement {A B D n step P : ℕ} {Q : ℕ → ℕ}
    (hA : 0 < A) (hB : 1 < B) (hD : 0 < D) (hn : 0 < n)
    (hstep : 0 < step) (hP : 0 < P) (hc : B.Coprime P)
    (hf : ∀ i, D * Q i = A * B ^ i + 1) :
    ∃ h t p : ℕ, 0 < h ∧ step ∣ h ∧ 0 < t ∧ step ∣ t ∧
      p.Prime ∧ ¬p ∣ P ∧ ∀ k, p ∣ Q (n + h + k * t) := by
  have hQ : 0 < Q n := by
    by_contra! hh
    have hzero : Q n = 0 := by omega
    have he := hf n
    rw [hzero, Nat.mul_zero] at he
    omega
  have hcop := Nat.coprime_mul_iff_right.mpr ⟨base_coprime hn hf, hc⟩
  obtain ⟨h, z, hh, hdiv, hz, hpow⟩ :=
    euler_multiple hB (Nat.mul_pos (Nat.mul_pos hD hQ) hP) hstep hcop
  let w := 1 + A * B ^ n * P * z
  have hshift : Q (n + h) = Q n * w := by
    have he := quotient_shift (n := n) (s := Q n * P) hD hf
      (show B ^ h = 1 + D * (Q n * P) * z by simpa only [Nat.mul_assoc] using hpow)
    rw [he]
    dsimp [w]
    ring
  have hw : 1 < w := by
    have hpw : 0 < B ^ n := pow_pos (by omega) n
    have hprod := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hpw) hP) hz
    dsimp [w]
    omega
  let p := w.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : w ≠ 1)
  have hpw : p ∣ w := Nat.minFac_dvd w
  have hav : ¬p ∣ P := by
    intro hd
    obtain ⟨v, hv⟩ := hd
    have ht : p ∣ A * B ^ n * P * z := ⟨A * B ^ n * v * z, by rw [hv]; ring⟩
    have hsmall : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hbad := Nat.mod_eq_zero_of_dvd hpw
    change (1 + A * B ^ n * P * z) % p = 0 at hbad
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, hsmall, Nat.add_zero, hsmall] at hbad
    omega
  have hpQ : p ∣ Q (n + h) := by rw [hshift]; exact dvd_mul_of_dvd_right hpw _
  have hcop2 : B.Coprime (D * p) := Nat.Coprime.of_dvd_right
    (Nat.mul_dvd_mul_left D hpQ) (base_coprime (by omega : 0 < n + h) hf)
  obtain ⟨t, u, ht, hdivt, _, hpow2⟩ := euler_multiple hB (Nat.mul_pos hD hp.pos) hstep hcop2
  refine ⟨h, t, p, hh, hdiv, ht, hdivt, hp, hav, ?_⟩
  intro k
  induction k with
  | zero => simpa using hpQ
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, quotient_shift hD hf hpow2]
    apply dvd_add ih
    exact ⟨A * B ^ (n + h + k * t) * u, by ring⟩

end W9061570.CompositeWindows
