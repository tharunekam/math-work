import AffineFiber

namespace Erdos203Work.MovingStripe

open PeriodicDiagonal

abbrev A : ℕ := 178188060825470896143770318536916616658062596838779666245437993029493151087734099797958927473552935829893942937904046508250840828017814666685273133095110
abbrev m : ℕ := 23724430045115906470279263802277905767226279265867913164562665677528280916365955369456876322157670088008439454153719341666040107550681774510489136679769

private def oldRows : Fin 31 → AffineFiber :=
  ![⟨7,3,2,1,4,6⟩,
    ⟨5,2,1,3,0,4⟩,
    ⟨31,3,24,1,0,30⟩,
    ⟨127,3,72,1,54,126⟩,
    ⟨17,3,14,1,14,16⟩,
    ⟨73,25,4,3,16,36⟩,
    ⟨11,2,1,8,1,10⟩,
    ⟨13,2,1,4,6,12⟩,
    ⟨43,3,27,1,21,42⟩,
    ⟨19,2,1,13,16,18⟩,
    ⟨41,6,26,15,14,40⟩,
    ⟨337,100,152,157,152,168⟩,
    ⟨241,49,95,91,75,120⟩,
    ⟨29,2,1,5,3,28⟩,
    ⟨113,3,12,1,52,112⟩,
    ⟨71,49,3,13,26,35⟩,
    ⟨37,2,1,26,10,36⟩,
    ⟨631,3,98,1,224,630⟩,
    ⟨97,25,17,35,33,48⟩,
    ⟨673,25,91,142,315,336⟩,
    ⟨61,2,1,6,3,60⟩,
    ⟨281,3,204,1,68,280⟩,
    ⟨577,48,37,141,25,144⟩,
    ⟨3361,484,550,1157,670,1680⟩,
    ⟨181,2,1,56,43,180⟩,
    ⟨211,2,1,43,57,210⟩,
    ⟨2017,25,15,515,51,1008⟩,
    ⟨421,2,1,404,387,420⟩,
    ⟨1009,121,443,51,491,504⟩,
    ⟨2521,289,989,890,683,1260⟩,
    ⟨13441,1813,1091,575,359,1680⟩]

private def addedRows : Fin 26 → AffineFiber :=
  ![⟨101,2,1,69,49,100⟩,
    ⟨109,6,57,52,21,108⟩,
    ⟨151,6,70,81,10,150⟩,
    ⟨271,6,154,117,142,270⟩,
    ⟨379,2,1,137,79,378⟩,
    ⟨401,3,26,1,34,400⟩,
    ⟨433,25,39,200,165,216⟩,
    ⟨541,2,1,104,313,540⟩,
    ⟨601,9,54,38,6,75⟩,
    ⟨701,2,1,429,317,700⟩,
    ⟨757,2,1,84,79,756⟩,
    ⟨1051,7,27,265,999,1050⟩,
    ⟨1201,229,283,97,271,300⟩,
    ⟨1801,233,396,133,324,450⟩,
    ⟨2161,529,499,245,253,1080⟩,
    ⟨2801,3,58,1,2146,2800⟩,
    ⟨4201,121,388,1205,1552,2100⟩,
    ⟨4801,2401,1199,235,203,1200⟩,
    ⟨6301,1000,193,320,97,2100⟩,
    ⟨7561,169,3529,3063,1843,3780⟩,
    ⟨12601,121,5359,6143,463,6300⟩,
    ⟨14401,240,901,1665,3529,3600⟩,
    ⟨15121,14491,68,875,836,1080⟩,
    ⟨30241,14641,2618,3845,2954,7560⟩,
    ⟨55201,19905,799,916,523,1200⟩,
    ⟨110251,53096,1899,3049,333,3150⟩]

private def exceptions : Fin 20 → ℕ × ℕ :=
  ![(37,0), (109,0), (313,2520), (649,2520), (1087,2520), (1369,2520), (1789,0), (1909,0), (2329,2520), (2347,2520), (2629,0), (2833,2520), (3169,2520), (3607,2520), (3889,2520), (4069,0), (4093,0), (4813,0), (4849,2520), (4867,2520)]

private instance (r : AffineFiber) (k l : ℕ) : Decidable (r.Hit k l) :=
  inferInstanceAs (Decidable ((r.a * k + r.b * l) % r.n = r.c % r.n))

set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 12000

private theorem oldFacts : ∀ i : Fin 31,
    (oldRows i).Valid A m ∧ (oldRows i).n ∣ 5040 := by decide

private theorem addedFacts : ∀ i : Fin 26,
    (addedRows i).Valid A m ∧ (addedRows i).n ∣ 75600 := by decide

private theorem coarse : ∀ (b : Fin 40) (j : Fin 126) (s : Fin 2),
    (∃ i : Fin 31, (oldRows i).Hit (126 * b.val + j.val) (2520 * s.val)) ∨
    (∃ t : Fin 20, exceptions t = (126 * b.val + j.val, 2520 * s.val)) := by decide

private theorem finer : ∀ (t : Fin 20) (u v : Fin 15), ∃ i : Fin 26,
    (addedRows i).Hit ((exceptions t).1 + 5040 * u.val)
      ((exceptions t).2 + 5040 * v.val) := by decide

private theorem periodic {r : AffineFiber} {D k l : ℕ}
    (hd : r.n ∣ D) (hh : r.Hit k l) (u v : ℕ) :
    r.Hit (k + D * u) (l + D * v) := by
  have hz : D ≡ 0 [MOD r.n] := (Nat.modEq_zero_iff_dvd).2 hd
  have hk : k + D * u ≡ k [MOD r.n] := by
    simpa using (Nat.ModEq.refl k).add (hz.mul_right u)
  have hl : l + D * v ≡ l [MOD r.n] := by
    simpa using (Nat.ModEq.refl l).add (hz.mul_right v)
  exact ((hk.mul_left r.a).add (hl.mul_left r.b)).trans hh

/-- All horizontal exponents are protected along every vertical multiple of 2520. -/
theorem full_rows (k t : ℕ) : Protected A m (2 ^ k * 3 ^ (2520 * t)) := by
  let k₀ := k % 5040
  let b : Fin 40 := ⟨k₀ / 126, by dsimp [k₀]; omega⟩
  let j : Fin 126 := ⟨k₀ % 126, Nat.mod_lt _ (by decide)⟩
  let s : Fin 2 := ⟨t % 2, Nat.mod_lt _ (by decide)⟩
  let u : Fin 15 := ⟨k / 5040 % 15, Nat.mod_lt _ (by decide)⟩
  let v : Fin 15 := ⟨t / 2 % 15, Nat.mod_lt _ (by decide)⟩
  rcases coarse b j s with ⟨i, hi⟩ | ⟨n, hn⟩
  · apply (oldRows i).protected_of_hit (oldFacts i).1
    have lifted := periodic (oldFacts i).2 hi (k / 5040) (t / 2)
    have hk : 126 * b.val + j.val + 5040 * (k / 5040) = k := by
      dsimp [b,j,k₀]; omega
    have hl : 2520 * s.val + 5040 * (t / 2) = 2520 * t := by
      dsimp [s]; omega
    simpa only [hk, hl] using lifted
  · obtain ⟨i, hi⟩ := finer n u v
    apply (addedRows i).protected_of_hit (addedFacts i).1
    rw [hn] at hi
    have lifted := periodic (addedFacts i).2 hi (k / 5040 / 15) (t / 2 / 15)
    have hk : 126 * b.val + j.val + 5040 * u.val + 75600 * (k / 5040 / 15) = k := by
      dsimp [b,j,u,k₀]; omega
    have hl : 2520 * s.val + 5040 * v.val + 75600 * (t / 2 / 15) = 2520 * t := by
      dsimp [s,v]; omega
    simpa only [Prod.fst, Prod.snd, hk, hl] using lifted

end Erdos203Work.MovingStripe
