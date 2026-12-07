import AffineFiber

namespace Erdos203Work.MovingStripe2160

open PeriodicDiagonal

abbrev A : ℕ := 1285688824209494265797510236967851789720707940736338406605855030939759886911902154566491010
abbrev m : ℕ := 223908495812091107217145965869115019092413189709952763500224195378543512008408113073736707

private def oldRows : Fin 17 → AffineFiber :=
  ![⟨5,2,1,3,1,4⟩,
    ⟨7,3,2,1,2,6⟩,
    ⟨11,2,1,8,8,10⟩,
    ⟨13,2,1,4,6,12⟩,
    ⟨17,3,14,1,2,16⟩,
    ⟨19,2,1,13,2,18⟩,
    ⟨31,3,24,1,18,30⟩,
    ⟨37,2,1,26,26,36⟩,
    ⟨41,6,26,15,24,40⟩,
    ⟨61,2,1,6,0,60⟩,
    ⟨73,25,4,3,20,36⟩,
    ⟨97,25,17,35,43,48⟩,
    ⟨109,6,57,52,24,108⟩,
    ⟨181,2,1,56,36,180⟩,
    ⟨241,49,95,91,45,120⟩,
    ⟨433,25,39,200,69,216⟩,
    ⟨577,48,37,141,47,144⟩]

private def newRows : Fin 22 → AffineFiber :=
  ![⟨29,2,1,5,12,28⟩,
    ⟨43,3,27,1,18,42⟩,
    ⟨71,49,3,13,33,35⟩,
    ⟨113,3,12,1,80,112⟩,
    ⟨127,3,72,1,0,126⟩,
    ⟨163,2,1,101,114,162⟩,
    ⟨211,2,1,43,6,210⟩,
    ⟨271,6,154,117,204,270⟩,
    ⟨281,3,204,1,64,280⟩,
    ⟨337,100,152,157,144,168⟩,
    ⟨379,2,1,137,348,378⟩,
    ⟨421,2,1,404,156,420⟩,
    ⟨541,2,1,104,336,540⟩,
    ⟨631,3,98,1,138,630⟩,
    ⟨757,2,1,84,624,756⟩,
    ⟨811,3,717,1,792,810⟩,
    ⟨2521,289,989,890,624,1260⟩,
    ⟨2593,2401,256,85,456,648⟩,
    ⟨6481,49,2188,1755,168,3240⟩,
    ⟨7561,169,3529,3063,24,3780⟩,
    ⟨15121,14491,68,875,888,1080⟩,
    ⟨30241,14641,2618,3845,3048,7560⟩]

private def residue : Fin 2 → ℕ := ![96,156]

private instance (r : AffineFiber) (k l : ℕ) : Decidable (r.Hit k l) :=
  inferInstanceAs (Decidable ((r.a * k + r.b * l) % r.n = r.c % r.n))

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 150000

private theorem oldFacts : ∀ i : Fin 17,
    (oldRows i).Valid A m ∧ (oldRows i).n ∣ (oldRows i).a * 5040 ∧
    (oldRows i).n ∣ (oldRows i).b * 2160 := by decide

private theorem newFacts : ∀ i : Fin 22,
    (newRows i).Valid A m ∧ (newRows i).n ∣ (newRows i).a * 11340 ∧
    (newRows i).n ∣ (newRows i).b * 136080 := by decide

private theorem coarse : ∀ (b : Fin 40) (j : Fin 126),
    (∃ i : Fin 17, (oldRows i).Hit (126 * b.val + j.val) 0) ∨
    (∃ s : Fin 2, (126 * b.val + j.val) % 180 = residue s) := by decide

private theorem finer : ∀ (s : Fin 2) (u v : Fin 63), ∃ i : Fin 22,
    (newRows i).Hit (residue s + 180 * u.val) (2160 * v.val) := by decide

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

/-- Every vertical multiple of 2160 is protected for every horizontal exponent. -/
theorem full_rows (k t : ℕ) : Protected A m (2 ^ k * 3 ^ (2160 * t)) := by
  let k₀ := k % 5040
  let b : Fin 40 := ⟨k₀ / 126, by dsimp [k₀]; omega⟩
  let j : Fin 126 := ⟨k₀ % 126, Nat.mod_lt _ (by decide)⟩
  let u : Fin 63 := ⟨k / 180 % 63, Nat.mod_lt _ (by decide)⟩
  let v : Fin 63 := ⟨t % 63, Nat.mod_lt _ (by decide)⟩
  have hk₀ : 126 * b.val + j.val = k % 5040 := by dsimp [b,j,k₀]; omega
  rcases coarse b j with ⟨i, hi⟩ | ⟨s, hs⟩
  · apply (oldRows i).protected_of_hit (oldFacts i).1
    have lifted := periodic (oldFacts i).2.1 (oldFacts i).2.2 hi (k / 5040) t
    have hk : 126 * b.val + j.val + 5040 * (k / 5040) = k := by omega
    simpa only [hk, Nat.zero_add] using lifted
  · rw [hk₀, Nat.mod_mod_of_dvd k (by decide : 180 ∣ 5040)] at hs
    obtain ⟨i, hi⟩ := finer s u v
    apply (newRows i).protected_of_hit (newFacts i).1
    have lifted := periodic (newFacts i).2.1 (newFacts i).2.2 hi (k / 180 / 63) (t / 63)
    have hk : residue s + 180 * u.val + 11340 * (k / 180 / 63) = k := by
      rw [← hs]; dsimp [u]; omega
    have hl : 2160 * v.val + 136080 * (t / 63) = 2160 * t := by dsimp [v]; omega
    simpa only [hk, hl] using lifted

end Erdos203Work.MovingStripe2160
