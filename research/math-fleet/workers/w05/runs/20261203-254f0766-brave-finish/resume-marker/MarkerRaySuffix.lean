
/-! A changed multiplicity of a large coin also forces a rank-step ray.
Candidate until the exact source passes the kernel. -/
namespace OMA.CoinPredecessor489584
open OMA.S_mo_489584 OMA.CoinMaximum489584

theorem rank_step_ray_of_large_count_change {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S)
    (hx : 2^q * Q ≤ x)
    (hchange : ∃ c, 2^q * Q < c ∧ (R (x+Q)).count c ≠ (R x).count c)
    (hstep : (R (x+Q)).card ≤ q) :
    ∀ t : ℕ, (R (x+Q+t*Q)).card ≤ q := by
  classical
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_contra! hfail
    have ht : 0 < t := by
      by_contra! he
      have he0 : t = 0 := by omega
      simp only [he0, Nat.zero_mul, Nat.add_zero] at hfail
      omega
    have forced (i : ℕ) (hi : i ≤ q) (hit : 2^i ≤ t) :
        (2^i * Q) ::ₘ R (x+Q+(t-2^i)*Q) = R (x+Q+t*Q) := by
      have hpow : 0 < 2^i := Nat.pow_pos (by decide)
      have hprev := ih (t-2^i) (by omega)
      have he : 2^i*Q + (x+Q+(t-2^i)*Q) = x+Q+t*Q := by
        have hm := congrArg (fun a : ℕ => a*Q) (Nat.sub_add_cancel hit)
        simp only [Nat.add_mul] at hm
        omega
      apply eq_of_first_failure hu (hR (x+Q+t*Q)) hfail
      · rw [← he]
        exact cons_rep (hpows i hi) (hR _).1
      · rw [Multiset.card_cons]
        omega
    have hzero := forced 0 (by omega) (by simpa only [pow_zero] using (show 1 ≤ t by omega))
    have hupper : (R (x+Q+t*Q)).card ≤ q+1 := by
      rw [← hzero, Multiset.card_cons]
      have hprev := ih (t-2^0) (by simp; omega)
      omega
    have hcard : (R (x+Q+t*Q)).card = q+1 := by omega
    by_cases hbig : 2^q ≤ t
    · have hsub : gridPowers Q (q+1) ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        have hit : 2^i ≤ t :=
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ q)).trans hbig
        rw [← forced i (by omega) hit]
        exact Multiset.mem_cons_self _ _
      have he := Multiset.eq_of_le_of_card_le hsub
        (by rw [gridPowers_card]; exact hupper)
      have hs := gridPowers_sum Q (q+1)
      rw [he, (hR _).1.2] at hs
      have hm := Nat.mul_le_mul_right Q hbig
      have hp : 2^(q+1)*Q = 2^q*Q + 2^q*Q := by
        rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
      rw [hp] at hs
      omega
    · have hex : ∃ j : ℕ, t < 2^j := ⟨q, by omega⟩
      let j := Nat.find hex
      have hjt : t < 2^j := Nat.find_spec hex
      have hjq : j ≤ q := Nat.find_min' hex (by omega)
      have hjpos : 0 < j := by
        by_contra! he
        have hj0 : j = 0 := by omega
        simp only [hj0, pow_zero] at hjt
        omega
      have hjmin : ∀ i < j, 2^i ≤ t := by
        intro i hi
        have hnot := Nat.find_min hex hi
        omega
      have hsub : gridPowers Q j ≤ R (x+Q+t*Q) := by
        apply (Multiset.le_iff_subset (gridPowers_nodup Q _ hQ)).2
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_gridPowers.mp ha
        rw [← forced i (by omega) (hjmin i hi)]
        exact Multiset.mem_cons_self _ _
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.mp hsub
      have hVshort : IsShortest S V.sum V := by
        have hs := hR (x+Q+t*Q)
        rw [hV, add_comm (gridPowers Q j) V] at hs
        exact shortest_part hs
      have hVcard : j+V.card = q+1 := by
        rw [hV, Multiset.card_add, gridPowers_card] at hcard
        exact hcard
      let z := 2^j-1-t
      have hzt : z+t+1 = 2^j := by dsimp [z]; omega
      have hzlt : z < 2^(j-1) := by
        have hjm := hjmin (j-1) (by omega)
        have hjrec : j = (j-1)+1 := by omega
        have hp : 2^j = 2^(j-1)+2^(j-1) := by
          conv_lhs => rw [hjrec, pow_succ, Nat.mul_two]
        omega
      have hVs : V.sum+z*Q = x+Q := by
        have hs := (hR (x+Q+t*Q)).1.2
        rw [hV, Multiset.sum_add] at hs
        have hgrid := gridPowers_sum Q j
        have hm := congrArg (fun a : ℕ => a*Q) hzt
        simp only [Nat.add_mul, Nat.one_mul] at hm
        omega
      by_cases hz : z = 0
      · have he : 2^j*Q+x = x+Q+t*Q := by
          have hm := congrArg (fun a : ℕ => a*Q) hzt
          simp only [hz, Nat.zero_add, Nat.add_mul, Nat.one_mul] at hm
          omega
        have hother : (2^j*Q) ::ₘ R x = R (x+Q+t*Q) := by
          apply eq_of_first_failure hu (hR _) hfail
          · rw [← he]
            exact cons_rep (hpows j hjq) (hR x).1
          · rw [Multiset.card_cons, hfx]
        obtain ⟨c, hc, hcount⟩ := hchange
        have hjpow : 2^j*Q ≤ 2^q*Q :=
          Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0 < 2) hjq)
        have hcne : c ≠ 2^j*Q := by omega
        have hcgrid : c ∉ gridPowers Q j := by
          intro hm
          obtain ⟨i, hi, heq⟩ := mem_gridPowers.mp hm
          have hipow : 2^i*Q ≤ 2^q*Q :=
            Nat.mul_le_mul_right Q (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ q))
          omega
        have hVs0 : V.sum = x+Q := by
          simpa only [hz, Nat.zero_mul, Nat.add_zero] using hVs
        have hVeq : V = R (x+Q) := shortest_unique hu
          (by simpa only [hVs0] using hVshort) (hR (x+Q))
        have hc1 := congrArg (fun M : Multiset ℕ => M.count c) hother
        rw [Multiset.count_cons_of_ne hcne] at hc1
        have hc2 := congrArg (fun M : Multiset ℕ => M.count c) hV
        rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hcgrid, Nat.zero_add, hVeq] at hc2
        exact hcount (hc2.symm.trans hc1.symm)
      · have hzpos : 0 < z := by omega
        obtain ⟨T, hT, hTc⟩ := exists_short_binary_scaled Q (j-1) (z-1)
          (fun i hi => hpows i (by omega)) (by omega)
        have hrep : IsRep S x (V+T) := by
          refine ⟨?_, ?_⟩
          · intro a ha
            rcases Multiset.mem_add.mp ha with hm | hm
            · exact hVshort.1.1 a hm
            · exact hT.1 a hm
          · rw [Multiset.sum_add, hT.2]
            have hm := congrArg (fun a : ℕ => a*Q)
              (show (z-1)+1=z by omega)
            simp only [Nat.add_mul, Nat.one_mul] at hm
            omega
        have hc := (hR x).2 (V+T) hrep
        rw [hfx, Multiset.card_add] at hc
        omega

end OMA.CoinPredecessor489584
#print axioms OMA.CoinPredecessor489584.rank_step_ray_of_large_count_change
