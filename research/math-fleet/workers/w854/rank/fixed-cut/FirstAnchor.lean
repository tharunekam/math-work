import SharedRanks

/-! A complete forward rank at the first input with a nonempty semiprime
correction for the common cutoff 838. The original bounded wheel certifies the first 351,960 odd positions. Subsequent
blocks have at most 8,192 odd positions and the bounded wheel supplies each
semiprime rank. -/

open H2Masks H2SegT H1P2E CompactRank10425Wheel
namespace W854.FixedCut.Pilot

private def primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829]

private theorem primes_enum : primes = (List.range 839).filter (fun p => decide p.Prime) := by decide +kernel

private theorem primes_ok : PrimeList (839-1) primes := by
  rw [primes_enum]
  constructor
  · exact List.nodup_range.filter _
  · intro p
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hp⟩
      exact ⟨hp, by omega⟩
    · rintro ⟨hp, h⟩
      exact ⟨by omega, hp⟩

private theorem segment (a s result : ℕ) (cap : s ≤ 524286)
    (checked : ecnt (segTab a s primes % 2^s) s = result) :
    Fc 839 (a+s) = Fc 839 a + result := by
  have h := Fc_exact (A := a) (S := s) (t := s) (Y := 839) (k := 839)
    primes_ok (by decide) (Or.inl rfl) (le_refl _)
  rw [ecnt_spec (N := s) (Nat.mod_lt _ (Nat.two_pow_pos _)) cap (le_refl _)] at checked
  simpa only [checked] using h

private theorem cutoff_count : Nat.primeCounting 838 = 145 :=
  (WheelTableA10425.fast_correct 838 (by decide)).symm.trans (by decide +kernel)

private theorem first_rank : Nat.primeCounting 703919 = 56836 :=
  (WheelTableA10425.fast_correct 703919 (by decide)).symm.trans (by decide +kernel)

private theorem anchor351960 : Fc 839 351960 = 56692 := by
  have h := H2TargetRank.pi_from_fc (z := 703919) (k := 839) (a := 351960)
    (b := 838) (c := Fc 839 351960) (n := 145)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl cutoff_count
  rw [first_rank] at h
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor360152 : Fc 839 360152 = 57914 := by
  have h := segment 351960 8192 1222 (by decide) (by decide +kernel)
  simpa only [anchor351960] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor368344 : Fc 839 368344 = 59147 := by
  have h := segment 360152 8192 1233 (by decide) (by decide +kernel)
  simpa only [anchor360152] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor376536 : Fc 839 376536 = 60347 := by
  have h := segment 368344 8192 1200 (by decide) (by decide +kernel)
  simpa only [anchor368344] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor384728 : Fc 839 384728 = 61587 := by
  have h := segment 376536 8192 1240 (by decide) (by decide +kernel)
  simpa only [anchor376536] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor392920 : Fc 839 392920 = 62818 := by
  have h := segment 384728 8192 1231 (by decide) (by decide +kernel)
  simpa only [anchor384728] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor401112 : Fc 839 401112 = 64051 := by
  have h := segment 392920 8192 1233 (by decide) (by decide +kernel)
  simpa only [anchor392920] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor409304 : Fc 839 409304 = 65267 := by
  have h := segment 401112 8192 1216 (by decide) (by decide +kernel)
  simpa only [anchor401112] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor417496 : Fc 839 417496 = 66517 := by
  have h := segment 409304 8192 1250 (by decide) (by decide +kernel)
  simpa only [anchor409304] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor425688 : Fc 839 425688 = 67730 := by
  have h := segment 417496 8192 1213 (by decide) (by decide +kernel)
  simpa only [anchor417496] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor433880 : Fc 839 433880 = 68973 := by
  have h := segment 425688 8192 1243 (by decide) (by decide +kernel)
  simpa only [anchor425688] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor442072 : Fc 839 442072 = 70211 := by
  have h := segment 433880 8192 1238 (by decide) (by decide +kernel)
  simpa only [anchor433880] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor450264 : Fc 839 450264 = 71439 := by
  have h := segment 442072 8192 1228 (by decide) (by decide +kernel)
  simpa only [anchor442072] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor458456 : Fc 839 458456 = 72679 := by
  have h := segment 450264 8192 1240 (by decide) (by decide +kernel)
  simpa only [anchor450264] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor466648 : Fc 839 466648 = 73929 := by
  have h := segment 458456 8192 1250 (by decide) (by decide +kernel)
  simpa only [anchor458456] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor474840 : Fc 839 474840 = 75161 := by
  have h := segment 466648 8192 1232 (by decide) (by decide +kernel)
  simpa only [anchor466648] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor483032 : Fc 839 483032 = 76401 := by
  have h := segment 474840 8192 1240 (by decide) (by decide +kernel)
  simpa only [anchor474840] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor491224 : Fc 839 491224 = 77624 := by
  have h := segment 483032 8192 1223 (by decide) (by decide +kernel)
  simpa only [anchor483032] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor499416 : Fc 839 499416 = 78861 := by
  have h := segment 491224 8192 1237 (by decide) (by decide +kernel)
  simpa only [anchor491224] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor507608 : Fc 839 507608 = 80127 := by
  have h := segment 499416 8192 1266 (by decide) (by decide +kernel)
  simpa only [anchor499416] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor515800 : Fc 839 515800 = 81379 := by
  have h := segment 507608 8192 1252 (by decide) (by decide +kernel)
  simpa only [anchor507608] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor523992 : Fc 839 523992 = 82620 := by
  have h := segment 515800 8192 1241 (by decide) (by decide +kernel)
  simpa only [anchor515800] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor532184 : Fc 839 532184 = 83845 := by
  have h := segment 523992 8192 1225 (by decide) (by decide +kernel)
  simpa only [anchor523992] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor540376 : Fc 839 540376 = 85098 := by
  have h := segment 532184 8192 1253 (by decide) (by decide +kernel)
  simpa only [anchor532184] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor548568 : Fc 839 548568 = 86361 := by
  have h := segment 540376 8192 1263 (by decide) (by decide +kernel)
  simpa only [anchor540376] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor556760 : Fc 839 556760 = 87639 := by
  have h := segment 548568 8192 1278 (by decide) (by decide +kernel)
  simpa only [anchor548568] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor564952 : Fc 839 564952 = 88884 := by
  have h := segment 556760 8192 1245 (by decide) (by decide +kernel)
  simpa only [anchor556760] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor573144 : Fc 839 573144 = 90125 := by
  have h := segment 564952 8192 1241 (by decide) (by decide +kernel)
  simpa only [anchor564952] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor581336 : Fc 839 581336 = 91396 := by
  have h := segment 573144 8192 1271 (by decide) (by decide +kernel)
  simpa only [anchor573144] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem anchor586587 : Fc 839 586587 = 92208 := by
  have h := segment 581336 5251 812 (by decide) (by decide +kernel)
  simpa only [anchor581336] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pair_count :
    semiprimePart WheelTableA10425.fast WheelTableA10425.prime 1173174 838 0 1084 = 1361 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rank_1173174 : Nat.primeCounting 1173174 = 90991 := by
  apply from_fixed_cut (bound := 1400) (y := 838) (z := 1083)
    (rough := 92208) (pairs := 1361) WheelTableA10425.fast WheelTableA10425.prime
  · exact fun n hn => WheelTableA10425.fast_correct n (hn.trans (by decide))
  · exact fun n hn => WheelTableA10425.prime_ok n (hn.trans (by decide))
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact anchor586587
  · exact pair_count
  · decide +kernel

end W854.FixedCut.Pilot

#print axioms W854.FixedCut.Pilot.rank_1173174
