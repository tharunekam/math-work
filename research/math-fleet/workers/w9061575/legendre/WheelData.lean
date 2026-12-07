import Check
import Numbers

namespace A257926Finite.Legendre

theorem wheel_factor_le {q : ℕ} (hq : q.Prime) (hd : q ∣ 2310) : q ≤ 11 := by
  change q ∣ 2 * 3 * 5 * 7 * 11 at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)] at hd
  omega

theorem good_wheel (n : ℕ) : Good 11 n ↔ n.Coprime 2310 := by
  constructor
  · intro hg
    by_contra hn
    obtain ⟨q, hq, hd, hw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (not_lt_of_ge (wheel_factor_le hq hw)) (hg q hq hd)
  · intro hc q hq hd
    by_contra! hle
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hd, wheel_divisors q hq hle⟩ hc

private def fastWheelOK (a : ℕ) : Bool := decide
  (wheelSmall (a+1) = wheelSmall a + if (a+1).Coprime 2310 then 1 else 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_0_96 : allOK fastWheelOK 96 0 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_96_96 : allOK fastWheelOK 96 96 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_192_96 : allOK fastWheelOK 96 192 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_288_96 : allOK fastWheelOK 96 288 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_384_96 : allOK fastWheelOK 96 384 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_480_96 : allOK fastWheelOK 96 480 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_576_96 : allOK fastWheelOK 96 576 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_672_96 : allOK fastWheelOK 96 672 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_768_96 : allOK fastWheelOK 96 768 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_864_96 : allOK fastWheelOK 96 864 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_960_96 : allOK fastWheelOK 96 960 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1056_96 : allOK fastWheelOK 96 1056 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1152_96 : allOK fastWheelOK 96 1152 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1248_96 : allOK fastWheelOK 96 1248 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1344_96 : allOK fastWheelOK 96 1344 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1440_96 : allOK fastWheelOK 96 1440 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1536_96 : allOK fastWheelOK 96 1536 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1632_96 : allOK fastWheelOK 96 1632 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1728_96 : allOK fastWheelOK 96 1728 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1824_96 : allOK fastWheelOK 96 1824 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_1920_96 : allOK fastWheelOK 96 1920 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2016_96 : allOK fastWheelOK 96 2016 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2112_96 : allOK fastWheelOK 96 2112 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2208_96 : allOK fastWheelOK 96 2208 = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem fastWheelOK_2304_6 : allOK fastWheelOK 6 2304 = true := by decide +kernel

private theorem fastWheelOK_96_192 : allOK fastWheelOK 192 96 = true :=
  joinOK 96 96 96 fastWheelOK_96_96 fastWheelOK_192_96

private theorem fastWheelOK_0_288 : allOK fastWheelOK 288 0 = true :=
  joinOK 96 192 0 fastWheelOK_0_96 fastWheelOK_96_192

private theorem fastWheelOK_384_192 : allOK fastWheelOK 192 384 = true :=
  joinOK 96 96 384 fastWheelOK_384_96 fastWheelOK_480_96

private theorem fastWheelOK_288_288 : allOK fastWheelOK 288 288 = true :=
  joinOK 96 192 288 fastWheelOK_288_96 fastWheelOK_384_192

private theorem fastWheelOK_0_576 : allOK fastWheelOK 576 0 = true :=
  joinOK 288 288 0 fastWheelOK_0_288 fastWheelOK_288_288

private theorem fastWheelOK_672_192 : allOK fastWheelOK 192 672 = true :=
  joinOK 96 96 672 fastWheelOK_672_96 fastWheelOK_768_96

private theorem fastWheelOK_576_288 : allOK fastWheelOK 288 576 = true :=
  joinOK 96 192 576 fastWheelOK_576_96 fastWheelOK_672_192

private theorem fastWheelOK_960_192 : allOK fastWheelOK 192 960 = true :=
  joinOK 96 96 960 fastWheelOK_960_96 fastWheelOK_1056_96

private theorem fastWheelOK_864_288 : allOK fastWheelOK 288 864 = true :=
  joinOK 96 192 864 fastWheelOK_864_96 fastWheelOK_960_192

private theorem fastWheelOK_576_576 : allOK fastWheelOK 576 576 = true :=
  joinOK 288 288 576 fastWheelOK_576_288 fastWheelOK_864_288

private theorem fastWheelOK_0_1152 : allOK fastWheelOK 1152 0 = true :=
  joinOK 576 576 0 fastWheelOK_0_576 fastWheelOK_576_576

private theorem fastWheelOK_1248_192 : allOK fastWheelOK 192 1248 = true :=
  joinOK 96 96 1248 fastWheelOK_1248_96 fastWheelOK_1344_96

private theorem fastWheelOK_1152_288 : allOK fastWheelOK 288 1152 = true :=
  joinOK 96 192 1152 fastWheelOK_1152_96 fastWheelOK_1248_192

private theorem fastWheelOK_1536_192 : allOK fastWheelOK 192 1536 = true :=
  joinOK 96 96 1536 fastWheelOK_1536_96 fastWheelOK_1632_96

private theorem fastWheelOK_1440_288 : allOK fastWheelOK 288 1440 = true :=
  joinOK 96 192 1440 fastWheelOK_1440_96 fastWheelOK_1536_192

private theorem fastWheelOK_1152_576 : allOK fastWheelOK 576 1152 = true :=
  joinOK 288 288 1152 fastWheelOK_1152_288 fastWheelOK_1440_288

private theorem fastWheelOK_1824_192 : allOK fastWheelOK 192 1824 = true :=
  joinOK 96 96 1824 fastWheelOK_1824_96 fastWheelOK_1920_96

private theorem fastWheelOK_1728_288 : allOK fastWheelOK 288 1728 = true :=
  joinOK 96 192 1728 fastWheelOK_1728_96 fastWheelOK_1824_192

private theorem fastWheelOK_2016_192 : allOK fastWheelOK 192 2016 = true :=
  joinOK 96 96 2016 fastWheelOK_2016_96 fastWheelOK_2112_96

private theorem fastWheelOK_2208_102 : allOK fastWheelOK 102 2208 = true :=
  joinOK 96 6 2208 fastWheelOK_2208_96 fastWheelOK_2304_6

private theorem fastWheelOK_2016_294 : allOK fastWheelOK 294 2016 = true :=
  joinOK 192 102 2016 fastWheelOK_2016_192 fastWheelOK_2208_102

private theorem fastWheelOK_1728_582 : allOK fastWheelOK 582 1728 = true :=
  joinOK 288 294 1728 fastWheelOK_1728_288 fastWheelOK_2016_294

private theorem fastWheelOK_1152_1158 : allOK fastWheelOK 1158 1152 = true :=
  joinOK 576 582 1152 fastWheelOK_1152_576 fastWheelOK_1728_582

private theorem fastWheelOK_0_2310 : allOK fastWheelOK 2310 0 = true :=
  joinOK 1152 1158 0 fastWheelOK_0_1152 fastWheelOK_1152_1158

theorem wheelSmall_correct (r : ℕ) (hr : r ≤ 2310) : phi r 11 = wheelSmall r := by
  induction r with
  | zero =>
    have he : wheelSmall 0 = 0 := by decide +kernel
    simpa [phi, roughSet] using he.symm
  | succ r ih =>
    have ht : wheelSmall (r+1) = wheelSmall r + if (r+1).Coprime 2310 then 1 else 0 :=
      of_decide_eq_true (getOK 2310 0 r (Nat.zero_le _) (by omega) fastWheelOK_0_2310)
    rw [phi_succ, ih (by omega), ht]
    by_cases hg : Good 11 (r+1)
    · simp [hg,(good_wheel _).mp hg]
    · have hc : ¬ (r+1).Coprime 2310 := fun h => hg ((good_wheel _).mpr h)
      simp [hg,hc]

theorem wheel_correct (x : ℕ) : wheel x = phi x (cutoff 0) := by
  have h0 : cutoff 0 = 11 := by decide +kernel
  have hN : wheelSmall 2310 = 480 := by decide +kernel
  have hr := wheelSmall_correct (x % 2310) (by omega)
  have hb := phi_blocks wheel_divisors (x%2310) (x/2310)
  have hw := wheelSmall_correct 2310 (by decide)
  rw [hN] at hw
  rw [hr, hw] at hb
  have he : x%2310 + x/2310*2310 = x := by omega
  rw [he] at hb
  rw [h0]
  exact hb.symm

end A257926Finite.Legendre
