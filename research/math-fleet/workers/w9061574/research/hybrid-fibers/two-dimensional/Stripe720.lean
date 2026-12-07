import AffineFiber

namespace Erdos203Work.MovingStripe720

open PeriodicDiagonal

abbrev A : ℕ := 70174161113621462797084886343165307557112168444662977575366291682230370753132810559081690661073830692940541133456102799967694435520284592843096109040463590506190
abbrev m : ℕ := 65943802454665869339122919637280232987111414343157210532201535571587671412706558015264200322580601361620538533755372168064644452471133263441013931256226888860767

def exceptions : List ℕ := [555,1131,1419,1995,2859,3435,4011,4299]

private def ordinary : Fin 17 → AffineFiber :=
  ![⟨5,2,1,3,1,4⟩,
    ⟨7,3,2,1,2,6⟩,
    ⟨11,2,1,8,8,10⟩,
    ⟨13,2,1,4,8,12⟩,
    ⟨17,3,14,1,2,16⟩,
    ⟨19,2,1,13,0,18⟩,
    ⟨31,3,24,1,18,30⟩,
    ⟨37,2,1,26,24,36⟩,
    ⟨41,6,26,15,4,40⟩,
    ⟨61,2,1,6,50,60⟩,
    ⟨73,25,4,3,12,36⟩,
    ⟨97,25,17,35,3,48⟩,
    ⟨181,2,1,56,150,180⟩,
    ⟨241,49,95,91,85,120⟩,
    ⟨577,48,37,141,135,144⟩,
    ⟨271,6,154,117,114,270⟩,
    ⟨193,25,17,42,75,96⟩]

private def broad : Fin 26 → AffineFiber :=
  ![⟨110251,53096,1899,3049,2484,3150⟩,
    ⟨13441,1813,1091,575,1306,1680⟩,
    ⟨6301,1000,193,320,1538,2100⟩,
    ⟨4801,2401,1199,235,334,1200⟩,
    ⟨4201,121,388,1205,2048,2100⟩,
    ⟨3361,484,550,1157,1220,1680⟩,
    ⟨2801,3,58,1,268,2800⟩,
    ⟨2017,25,15,515,102,1008⟩,
    ⟨1801,233,396,133,36,450⟩,
    ⟨1201,229,283,97,278,300⟩,
    ⟨1051,7,27,265,1032,1050⟩,
    ⟨701,2,1,429,446,700⟩,
    ⟨673,25,91,142,50,336⟩,
    ⟨601,9,54,38,39,75⟩,
    ⟨421,2,1,404,26,420⟩,
    ⟨401,3,26,1,116,400⟩,
    ⟨337,100,152,157,136,168⟩,
    ⟨281,3,204,1,264,280⟩,
    ⟨211,2,1,43,176,210⟩,
    ⟨151,6,70,81,20,150⟩,
    ⟨127,3,72,1,108,126⟩,
    ⟨113,3,12,1,72,112⟩,
    ⟨101,2,1,69,86,100⟩,
    ⟨71,49,3,13,28,35⟩,
    ⟨43,3,27,1,6,42⟩,
    ⟨29,2,1,5,18,28⟩]

private def middle : Fin 4 → AffineFiber :=
  ![⟨109,6,57,52,18,108⟩,
    ⟨271,6,154,117,114,270⟩,
    ⟨541,2,1,104,6,540⟩,
    ⟨15121,14491,68,875,408,1080⟩]

private def last : Fin 15 → AffineFiber :=
  ![⟨331777,331489,3887,1947,3333,5184⟩,
    ⟨10369,169,644,3409,156,5184⟩,
    ⟨8641,289,3251,1294,3153,4320⟩,
    ⟨6481,49,2188,1755,204,3240⟩,
    ⟨3889,2066,583,376,213,648⟩,
    ⟨3457,49,597,47,1287,1728⟩,
    ⟨2593,2401,256,85,96,648⟩,
    ⟨2161,529,499,245,537,1080⟩,
    ⟨1621,2,1,1548,843,1620⟩,
    ⟨1297,100,239,4,21,648⟩,
    ⟨1153,25,62,215,282,576⟩,
    ⟨811,3,717,1,351,810⟩,
    ⟨433,25,39,200,117,216⟩,
    ⟨193,25,17,42,75,96⟩,
    ⟨163,2,1,101,69,162⟩]

private instance (r : AffineFiber) (k l : ℕ) : Decidable (r.Hit k l) :=
  inferInstanceAs (Decidable ((r.a * k + r.b * l) % r.n = r.c % r.n))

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


private theorem ordinaryFacts : ∀ i : Fin 17,
    (ordinary i).Valid A m ∧ (ordinary i).n ∣ (ordinary i).a * 4320 ∧
    (ordinary i).n ∣ (ordinary i).b * 720 := by decide

private theorem broadFacts : ∀ i : Fin 26,
    (broad i).Valid A m ∧ (broad i).n ∣ (broad i).a * 8400 ∧
    (broad i).n ∣ (broad i).b * 100800 := by decide

private theorem broadCover : ∀ (u v : Fin 140), ∃ i : Fin 26,
    (broad i).Hit (26 + 60 * u.val) (720 * v.val) := by decide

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

private theorem middleFacts : ∀ i : Fin 4,
    (middle i).Valid A m ∧ (middle i).n ∣ (middle i).a * 540 ∧
    (middle i).n ∣ (middle i).b * 2160 := by decide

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

private theorem lastFacts : ∀ i : Fin 15,
    (last i).Valid A m ∧ (last i).n ∣ (last i).a * 25920 ∧
    (last i).n ∣ (last i).b * 25920 := by decide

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
