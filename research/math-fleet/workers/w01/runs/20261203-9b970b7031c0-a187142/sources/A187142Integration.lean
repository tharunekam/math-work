-- This component is assembled after Bridge, Certificate, Stream, Minimum and Comparison.
namespace A187142Integration

open GenContFract A187142CF A187142Cert

theorem nonsquare_count {k : ℕ} (hv : Valid k) :
    (OMA.S_oeis_a187142.cfTerms k).ncard =
      (insert k.sqrt (Finset.univ.image
        (fun i : Fin (length k) => digit k i.val))).card := by
  let c : Fin (length k) → IntFractPair ℝ := fun i =>
    IntFractPair.of (completeQuotient k (atState k i.val).1 (atState k i.val).2)
  have hnz : ∀ i, (c i).fr ≠ 0 := by
    intro i
    obtain ⟨hd, hd', hm, hk⟩ := hv.step i
    exact (next_complete (floor_complete_div hd) hd hd'
      (by simpa only [digit] using hm) hk).1
  have hstep : ∀ i, IntFractPair.of (c i).fr⁻¹ =
      c ⟨(i.val + 1) % length k, Nat.mod_lt _ hv.positive⟩ := by
    intro i
    obtain ⟨hd, hd', hm, hk⟩ := hv.step i
    change IntFractPair.of (Int.fract (completeQuotient k
      (atState k i.val).1 (atState k i.val).2))⁻¹ = _
    rw [(next_complete (floor_complete_div hd) hd hd'
      (by simpa only [digit] using hm) hk).2]
  have hzero : IntFractPair.stream (Real.sqrt k) 0 =
      some (IntFractPair.of (completeQuotient k 0 1)) := by
    simp only [IntFractPair.stream_zero, completeQuotient, Nat.cast_zero,
      Nat.cast_one, add_zero, div_one]
  have hstart : IntFractPair.stream (Real.sqrt k) 1 =
      some (c ⟨0, hv.positive⟩) := by
    apply stream_transition (k := k) (m := 0) (d := 1) hzero (by decide) hv.head_d
    · simpa only [Nat.add_zero, Nat.div_one, Nat.mul_one, Nat.zero_add] using hv.head_m.symm
    · simpa only [hv.head_m, Nat.one_mul] using hv.head_product
  have hdigits : ∀ i, (c i).b = (digit k i.val : ℤ) := by
    intro i
    exact floor_complete_div (hv.step i).1
  have ht : ∀ n, (GenContFract.of (Real.sqrt k)).s.get? n =
      some ⟨1, (digit k (n % length k) : ℝ)⟩ := by
    intro n
    simpa only [hdigits, Int.cast_natCast] using
      A187142Stream.tail_of_cycle (Real.sqrt k) (length k) hv.positive c hstart hnz hstep n
  change (A187142Stream.terms (Real.sqrt k)).ncard = _
  apply A187142Stream.terms_ncard_of_cycle (Real.sqrt k) k.sqrt (length k) hv.positive
    (fun i => digit k i.val) ?_ ht
  simp only [GenContFract.of_h_eq_floor, Real.floor_real_sqrt_eq_nat_sqrt,
    Int.cast_natCast]

theorem square_count {k : ℕ} (hk : k.sqrt * k.sqrt = k) :
    (OMA.S_oeis_a187142.cfTerms k).ncard = 1 := by
  have hs : Real.sqrt (k : ℝ) = (k.sqrt : ℝ) := by
    have h : (k : ℝ) = (k.sqrt : ℝ) ^ 2 := by
      rw [pow_two]
      exact_mod_cast hk.symm
    rw [h, Real.sqrt_sq (by positivity)]
  have hs' : Real.sqrt (k : ℝ) = ((k.sqrt : ℤ) : ℝ) := by simpa using hs
  simp only [OMA.S_oeis_a187142.cfTerms, hs', GenContFract.of_h_eq_floor,
    Int.floor_intCast, GenContFract.of_s_of_int, Stream'.Seq.get?_nil,
    reduceCtorEq, false_and, exists_false, Set.setOf_false,
    Set.insert_empty, Set.ncard_singleton]

theorem certified_count {k : ℕ} (hk : k ≤ 919) :
    (OMA.S_oeis_a187142.cfTerms k).ncard = A187142Cert.count k := by
  by_cases hs : k.sqrt * k.sqrt = k
  · simpa only [A187142Cert.count, if_pos hs] using square_count hs
  · simpa only [A187142Cert.count, if_neg hs] using
      nonsquare_count (A187142Cert.valid_of_le hk hs)

end A187142Integration

theorem OMA.solution : OMA.R_oeis_a187142_R1.H1 := by
  apply A187142Minimum.finish
  intro k hk hbound
  exact (A187142Integration.certified_count hbound).trans
    (A187142Comparison.counts_agree hk hbound)
