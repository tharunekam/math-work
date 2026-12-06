import SharedRanks

/-! A complete forward rank at the first input with a nonempty semiprime
correction for the common cutoff 838. The two physical sieve segments and
the exact residual sum use the kernel. -/

open H2Masks H2SegT H1P2E CompactRank10425Wheel
namespace W854.FixedCut.Pilot

private def primes : List ℕ := (List.range 839).filter fun p => decide p.Prime

private theorem primes_ok : PrimeList (839-1) primes := by
  constructor
  · exact List.nodup_range.filter _
  · intro p
    simp only [primes, List.mem_filter, List.mem_range, decide_eq_true_eq]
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem first : Fc 839 300000 = 48954 := by
  have start : Fc 839 0 = 0 := by simp [Fc]
  have h := segment 0 300000 48954 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add, start] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem end_count : Fc 839 586587 = 92208 := by
  have h := segment 300000 286587 43254 (by decide) (by decide +kernel)
  simpa only [first] using h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem pair_count :
    semiprimePart Nat.primeCounting (fun p => decide p.Prime) 1173174 838 0 1084 = 1361 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rank_1173174 : Nat.primeCounting 1173174 = 90991 := by
  apply from_fixed_cut (bound := 1400) (y := 838) (z := 1083)
    (rough := 92208) (pairs := 1361) Nat.primeCounting (fun p => decide p.Prime)
  · intro _ _; rfl
  · intro n _; simp
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact end_count
  · exact pair_count
  · decide +kernel

end W854.FixedCut.Pilot

#print axioms W854.FixedCut.Pilot.rank_1173174
