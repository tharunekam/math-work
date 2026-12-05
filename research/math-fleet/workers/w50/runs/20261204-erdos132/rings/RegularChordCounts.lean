import RegularChordOrder

namespace Erdos132.RegularChordOrder

theorem count_between (n p : ℕ) (hp : p ≤ 1) : n/2 ≤ count n p ∧ count n p ≤ n/2+1 := by
  unfold count
  omega

theorem half_step_even {n : ℕ} (hn : Even n) : count n 1 = n/2 := by
  obtain ⟨m,size⟩ := hn
  rw [count_one]
  omega

theorem half_step_odd {n : ℕ} (hn : Odd n) : count n 1 = n/2+1 := by
  obtain ⟨m,size⟩ := hn
  rw [count_one]
  omega

/-- The aligned cross list has either the internal list length or one extra
entry, independently of the scales. -/
theorem length_difference {n p : ℕ} (hp : p ≤ 1) (r s : ℝ) :
    (crossList n p r s).length = (internalList n r).length ∨
    (crossList n p r s).length = (internalList n r).length+1 := by
  rw [cross_length,internal_length]
  obtain ⟨lo,hi⟩ := count_between n p hp
  omega

theorem card_difference {n p : ℕ} {r s : ℝ} (hn : 2 ≤ n) (hp : p ≤ 1) (hr : 0 < r) (hs : 0 < s) :
    (crossSpectrum n p r s).card = (internalSpectrum n r).card ∨
    (crossSpectrum n p r s).card = (internalSpectrum n r).card+1 := by
  rw [cross_card hn hp hr hs,internal_card hn hr]
  obtain ⟨lo,hi⟩ := count_between n p hp
  omega

end Erdos132.RegularChordOrder

#print axioms Erdos132.RegularChordOrder.count_between
#print axioms Erdos132.RegularChordOrder.half_step_even
#print axioms Erdos132.RegularChordOrder.half_step_odd
#print axioms Erdos132.RegularChordOrder.length_difference
#print axioms Erdos132.RegularChordOrder.card_difference
