import Mathlib

namespace Erdos1052.FixedSecondGeneration

/-- For a fixed positive integer N, the least residue of -N gives a bound on
the power of two dividing t+1 whenever q divides N and t divides q+1. -/
theorem residue_obstruction (N q t p d M : ℕ)
    (hN : N = p * q) (hq : q + 1 = d * t)
    (hd : 0 < d) (ht : 0 < t) (hM : 2 < M)
    (hn : 0 < N % M)
    (cut : 2 * N < (M - N % M) * (M - 2)) :
    ¬ M ∣ t + 1 := by
  intro h
  let z := p * (d + 1)
  have hid : N + z = p * d * (t + 1) := by
    calc
      N + z = p * ((q + 1) + d) := by rw [hN]; dsimp [z]; ring
      _ = p * d * (t + 1) := by rw [hq]; ring
  have hzdiv : M ∣ N + z := by
    rw [hid]
    exact dvd_mul_of_dvd_right h _
  have hlo : M - N % M ≤ z := by
    by_contra! neg
    have hnlt : N % M < M := Nat.mod_lt _ (by omega)
    have hlt : N % M + z < M := by omega
    have hz : (N + z) % M = 0 := Nat.mod_eq_zero_of_dvd hzdiv
    have he : (N % M + z) % M = (N + z) % M := Nat.mod_add_mod _ _ _
    rw [Nat.mod_eq_of_lt hlt, hz] at he
    omega
  have hpair : (d + 1) * (t - 1) ≤ 2 * q := by
    cases d with
    | zero => omega
    | succ u =>
      cases t with
      | zero => omega
      | succ v =>
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
        nlinarith [Nat.zero_le (u * (v + 2))]
  have htM : M ≤ t + 1 := Nat.le_of_dvd (by omega) h
  have hup : z * (t - 1) ≤ 2 * N := by
    simpa [z, hN, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      using Nat.mul_le_mul_left p hpair
  have hprod := Nat.mul_le_mul hlo (show M - 2 ≤ t - 1 by omega)
  omega

private def A : ℕ := (13313^64 + 1) / 2
private def B : ℕ := (39937^64 + 1) / 2
private def C : ℕ := (2^3328 + 1) / ((2^256 + 1) * 13313 * 39937)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem layerA_cut (q t p d : ℕ) (hN : A = p * q)
    (hq : q + 1 = d * t) (hd : 0 < d) (ht : 0 < t) :
    ¬ 2^439 ∣ t + 1 :=
  residue_obstruction A q t p d (2^439) hN hq hd ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem layerB_cut (q t p d : ℕ) (hN : B = p * q)
    (hq : q + 1 = d * t) (hd : 0 < d) (ht : 0 < t) :
    ¬ 2^491 ∣ t + 1 :=
  residue_obstruction B q t p d (2^491) hN hq hd ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem layerC_cut (q t p d : ℕ) (hN : C = p * q)
    (hq : q + 1 = d * t) (hd : 0 < d) (ht : 0 < t) :
    ¬ 2^1524 ∣ t + 1 :=
  residue_obstruction C q t p d (2^1524) hN hq hd ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms residue_obstruction
#print axioms layerA_cut
#print axioms layerB_cut
#print axioms layerC_cut

end Erdos1052.FixedSecondGeneration
