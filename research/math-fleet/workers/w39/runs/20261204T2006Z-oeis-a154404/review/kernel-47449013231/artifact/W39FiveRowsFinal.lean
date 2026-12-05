import W39FiveRowsBase0
import W39FiveRowsBase1
import W39FiveRowsBase2
import W39FiveRowsBase3
import W39FiveRowsBase4
import W39FiveRowsBase5
import W39FiveRowsBase6
import W39FiveRowsBase7
import W39FiveRowsLifts0
import W39FiveRowsLifts1
import W39FiveRowsLifts2
import W39FiveRowsLifts3
import W39FiveRowsLifts4
import W39FiveRowsLifts5
import W39FiveRowsLifts6
import W39FiveRowsLifts7
import W39FiveRowsLifts8
import W39FiveRowsLifts9
import W39FiveRowsLifts10
import W39FiveRowsLifts11
import W39FiveRowsLifts12

namespace W39FiveRows

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem baseChecked : PartialRowCover.Segment B R₀ holes 0 10080 :=
  (PartialRowCover.Segment.append (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseBatch0 baseBatch1) (PartialRowCover.Segment.append baseBatch2 baseBatch3)) (PartialRowCover.Segment.append (PartialRowCover.Segment.append baseBatch4 baseBatch5) (PartialRowCover.Segment.append baseBatch6 baseBatch7)))

theorem allClosed : ∀ y ∈ holes, Closed y :=
  (closed_append (closed_append (closed_append closedBatch0 (closed_append closedBatch1 closedBatch2)) (closed_append closedBatch3 (closed_append closedBatch4 closedBatch5))) (closed_append (closed_append closedBatch6 (closed_append closedBatch7 closedBatch8)) (closed_append (closed_append closedBatch9 closedBatch10) (closed_append closedBatch11 closedBatch12))))

theorem no_first_five_rows {n p s t : ℕ} (hn : n % M = R) (hp : Nat.Prime p)
    (ho : Odd p) (lo : 1 ≤ t) (hi : t ≤ 5) : n ≠ p + Nat.fib s + catalan t := by
  have h2 : 2 < p := by
    have hmin := hp.two_le
    obtain ⟨k, hk⟩ := ho
    omega
  have hnB : n % B = R₀ := calc
    n % B = (n % M) % B := (Nat.mod_mod_of_dvd n coarse.divides).symm
    _ = R % B := by rw [hn]
    _ = R₀ := coarse.residue
  have forbid (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 14 ∨ d = 42) :
      n ≠ p + Nat.fib s + d := by
    rcases PartialRowCover.covered_or_hole coarse.cycle (by decide) baseChecked s d hd with hit | hole
    · exact PartialRowCover.no_sum_of_rowOK (by decide) hnB hp h2 hit
    · exact allClosed (s % 10080, d) hole hn hp rfl
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · have hc : catalan 1 = 1 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid 1 (Or.inl rfl)
  · have hc : catalan 2 = 2 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid 2 (Or.inr (Or.inl rfl))
  · have hc : catalan 3 = 5 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid 5 (Or.inr (Or.inr (Or.inl rfl)))
  · have hc : catalan 4 = 14 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · have hc : catalan 5 = 42 := by rw [← HouZengCertificate.catalanValue_eq]; decide
    rw [hc]
    exact forbid 42 (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))

theorem registered_witness_index {n p s t : ℕ} (hn : n % M = R)
    (hw : HouZengCertificate.WitnessAt n (p, s, t)) : 6 ≤ t := by
  obtain ⟨hp, ho, _, _, ht, _, hsum⟩ := hw
  change 1 ≤ t at ht
  change p + Nat.fib s + catalan t = n at hsum
  by_contra! h
  have hi : t ≤ 5 := by omega
  exact (no_first_five_rows hn hp ho ht hi) hsum.symm

end W39FiveRows
