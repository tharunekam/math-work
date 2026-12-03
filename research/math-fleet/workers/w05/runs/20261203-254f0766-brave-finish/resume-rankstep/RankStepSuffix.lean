
/-!
The single-step ray lemma. This suffix is a candidate until the associated
kernel receipt records a successful run. It does not prove the original root.
-/
namespace OMA.CoinPredecessor489584

open OMA.S_mo_489584 OMA.CoinMaximum489584

private def gridPowers (Q : ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | j + 1 => (2^j * Q) ::ₘ gridPowers Q j

private theorem mem_gridPowers {a Q j : ℕ} :
    a ∈ gridPowers Q j ↔ ∃ i < j, a = 2^i * Q := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    rw [gridPowers, Multiset.mem_cons, ih]
    constructor
    · rintro (ha | ⟨i, hi, ha⟩)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨i, by omega, ha⟩
    · rintro ⟨i, hi, ha⟩
      by_cases he : i = j
      · exact Or.inl (he ▸ ha)
      · exact Or.inr ⟨i, by omega, ha⟩

private theorem gridPowers_card (Q j : ℕ) : (gridPowers Q j).card = j := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih => simp [gridPowers, ih]

private theorem gridPowers_sum (Q j : ℕ) :
    (gridPowers Q j).sum + Q = 2^j * Q := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    have hp : 2^(j+1) * Q = 2^j * Q + 2^j * Q := by
      rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
    rw [gridPowers, Multiset.sum_cons, hp]
    omega

private theorem gridPowers_nodup (Q j : ℕ) (hQ : 0 < Q) :
    (gridPowers Q j).Nodup := by
  induction j with
  | zero => simp [gridPowers]
  | succ j ih =>
    rw [gridPowers, Multiset.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨i, hi, he⟩ := mem_gridPowers.mp hm
    have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hi
    have := Nat.mul_lt_mul_of_pos_right hpow hQ
    omega

private theorem sum_map_scale (M : Multiset ℕ) (Q : ℕ) :
    (M.map (fun a => a*Q)).sum = M.sum * Q := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, Nat.add_mul]

/-- Strictly below the all-ones value, binary expansion omits a digit. -/
private theorem exists_short_binary_scaled {S : Set ℕ} (Q j n : ℕ)
    (hpows : ∀ i < j, 2^i * Q ∈ S) (hn : n+1 < 2^j) :
    ∃ T : Multiset ℕ, IsRep S (n*Q) T ∧ T.card < j := by
  obtain ⟨D, hD, hsum, hcard⟩ := exists_binary_finset j n (by omega)
  have hsub : D.val ≤ lowPowers j := by
    apply (Multiset.le_iff_subset D.nodup).2
    intro a ha
    exact mem_lowPowers.mpr (hD a (by simpa using ha))
  have hlt : D.card < j := by
    by_contra! hge
    have he : D.val = lowPowers j := Multiset.eq_of_le_of_card_le hsub
      (by rw [lowPowers_card]; exact hge)
    have hs := lowPowers_sum j
    rw [← he, hsum] at hs
    omega
  refine ⟨D.val.map (fun a => a*Q), ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := hD b (by simpa using hb)
    exact hpows i hi
  · rw [sum_map_scale, hsum]
  · simpa only [Multiset.card_map, Finset.card_def] using hlt

/-- A failed binary step from an optimum omitting that step propagates its
rank bound to the entire forward arithmetic progression. -/
theorem rank_step_ray {S : Set ℕ} (hu : UniqueSSR S)
    (R : ℕ → Multiset ℕ) (hR : ∀ n, IsShortest S n (R n))
    (x Q q : ℕ) (hQ : 0 < Q) (hq : 1 ≤ q)
    (hfx : (R x).card = q)
    (hpows : ∀ i ≤ q, 2^i * Q ∈ S)
    (hx : 2^q * Q ≤ x) (homit : Q ∉ R x)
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
        have hmem : Q ∈ (2^j*Q) ::ₘ R x := by
          rw [hother, ← hzero]
          exact Multiset.mem_cons.mpr (Or.inl (by simp))
        rcases Multiset.mem_cons.mp hmem with heq | hm
        · have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) hjpos
          have hlt := Nat.mul_lt_mul_of_pos_right hpow hQ
          simp only [pow_zero, Nat.one_mul] at hlt
          omega
        · exact homit hm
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

#print axioms OMA.CoinPredecessor489584.rank_step_ray
