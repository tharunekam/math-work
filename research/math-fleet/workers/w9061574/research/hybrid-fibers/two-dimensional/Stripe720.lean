import Stripe720Broad

namespace Erdos203Work.MovingStripe720

open PeriodicDiagonal

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

private theorem periodic {r : AffineFiber} {K L k l : ℕ}
    (hd : r.n ∣ r.a * K) (he : r.n ∣ r.b * L) (hh : r.Hit k l) (u v : ℕ) :
    r.Hit (k + K * u) (l + L * v) := by
  have hx : r.a * K ≡ 0 [MOD r.n] := Nat.modEq_zero_iff_dvd.2 hd
  have hy : r.b * L ≡ 0 [MOD r.n] := Nat.modEq_zero_iff_dvd.2 he
  have h0 : r.a * k + r.b * l ≡ r.c [MOD r.n] := hh
  change r.a * (k + K * u) + r.b * (l + L * v) ≡ r.c [MOD r.n]
  rw [show r.a * (k + K * u) + r.b * (l + L * v) =
    (r.a * k + r.b * l) + ((r.a * K) * u + (r.b * L) * v) by ring]
  simpa using h0.add ((hx.mul_right u).add (hy.mul_right v))


private theorem broadProtected (k t : ℕ) (hk : k % 60 = 26) :
    Protected A m (2 ^ k * 3 ^ (720 * t)) := by
  let u : Fin 140 := ⟨k / 60 % 140, Nat.mod_lt _ (by decide)⟩
  let v : Fin 140 := ⟨t % 140, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, hi⟩ := broadCover u v
  apply (broad i).protected_of_hit (broadFacts i).1
  have lifted := periodic (broadFacts i).2.1 (broadFacts i).2.2 hi (k / 60 / 140) (t / 140)
  have h₁ : 26 + 60 * u.val + 8400 * (k / 60 / 140) = k := by dsimp [u]; omega
  have h₂ : 720 * v.val + 100800 * (t / 140) = 720 * t := by dsimp [v]; omega
  simpa only [h₁, h₂] using lifted

private theorem middleCover : ∀ (u v : Fin 3), ∃ i : Fin 4,
    (middle i).Hit (6 + 180 * u.val) (720 * v.val) := by decide

private theorem middleProtected (k t : ℕ) (hk : k % 180 = 6) :
    Protected A m (2 ^ k * 3 ^ (720 * t)) := by
  let u : Fin 3 := ⟨k / 180 % 3, Nat.mod_lt _ (by decide)⟩
  let v : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, hi⟩ := middleCover u v
  apply (middle i).protected_of_hit (middleFacts i).1
  have lifted := periodic (middleFacts i).2.1 (middleFacts i).2.2 hi (k / 180 / 3) (t / 3)
  have h₁ : 6 + 180 * u.val + 540 * (k / 180 / 3) = k := by dsimp [u]; omega
  have h₂ : 720 * v.val + 2160 * (t / 3) = 720 * t := by dsimp [v]; omega
  simpa only [h₁, h₂] using lifted

private theorem lastCover : ∀ (u v : Fin 36), ∃ i : Fin 15,
    (last i).Hit (123 + 720 * u.val) (720 * v.val) := by decide

private theorem lastProtected (k t : ℕ) (hk : k % 720 = 123) :
    Protected A m (2 ^ k * 3 ^ (720 * t)) := by
  let u : Fin 36 := ⟨k / 720 % 36, Nat.mod_lt _ (by decide)⟩
  let v : Fin 36 := ⟨t % 36, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i, hi⟩ := lastCover u v
  apply (last i).protected_of_hit (lastFacts i).1
  have lifted := periodic (lastFacts i).2.1 (lastFacts i).2.2 hi (k / 720 / 36) (t / 36)
  have h₁ : 123 + 720 * u.val + 25920 * (k / 720 / 36) = k := by dsimp [u]; omega
  have h₂ : 720 * v.val + 25920 * (t / 36) = 720 * t := by dsimp [v]; omega
  simpa only [h₁, h₂] using lifted

private theorem coarse : ∀ (b : Fin 36) (j : Fin 120),
    (∃ i : Fin 17, (ordinary i).Hit (120 * b.val + j.val) 0) ∨
    (120 * b.val + j.val) % 60 = 26 ∨ (120 * b.val + j.val) % 180 = 6 ∨
    (120 * b.val + j.val) % 720 = 123 ∨ (120 * b.val + j.val) ∈ exceptions := by decide

/-- On the entire vertical stripe at multiples of 720, at least 4,312 of
the 4,320 horizontal residue classes have a proper divisor on this progression. -/
theorem almost_full_rows (k t : ℕ) (hk : k % 4320 ∉ exceptions) :
    Protected A m (2 ^ k * 3 ^ (720 * t)) := by
  let k₀ := k % 4320
  let b : Fin 36 := ⟨k₀ / 120, by dsimp [k₀]; omega⟩
  let j : Fin 120 := ⟨k₀ % 120, Nat.mod_lt _ (by decide)⟩
  have hk₀ : 120 * b.val + j.val = k % 4320 := by dsimp [b,j,k₀]; omega
  rcases coarse b j with ⟨i, hi⟩ | hb | hm | hl | hbad
  · apply (ordinary i).protected_of_hit (ordinaryFacts i).1
    have lifted := periodic (ordinaryFacts i).2.1 (ordinaryFacts i).2.2 hi (k / 4320) t
    have hx : 120 * b.val + j.val + 4320 * (k / 4320) = k := by omega
    simpa only [hx, Nat.zero_add] using lifted
  · rw [hk₀, Nat.mod_mod_of_dvd k (by decide : 60 ∣ 4320)] at hb
    exact broadProtected k t hb
  · rw [hk₀, Nat.mod_mod_of_dvd k (by decide : 180 ∣ 4320)] at hm
    exact middleProtected k t hm
  · rw [hk₀, Nat.mod_mod_of_dvd k (by decide : 720 ∣ 4320)] at hl
    exact lastProtected k t hl
  · rw [hk₀] at hbad
    exact (hk hbad).elim

end Erdos203Work.MovingStripe720
