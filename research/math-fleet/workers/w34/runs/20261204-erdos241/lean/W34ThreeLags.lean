import W34OrderedPairSums

/-!
# Reversing three successive differences in a B₃ pair sumset

For a path through four distinct members of the original set, all translates
by a member of the set survive in the forward order. No start survives in
the reverse order.
-/

open W34Signed W34Difference W34OrderedPairSums

namespace W34ThreeLags

/-- Starts of a four-point chain with ordered successive lags. -/
def startsThree (A : Finset ℕ) (t u v : ℤ) : Finset ℤ :=
  (starts A t u).filter fun s => s + t + u + v ∈ pairSums A

private theorem sum_mem {A : Finset ℕ} {y z : ℕ}
    (hy : y ∈ A) (hz : z ∈ A) : (y : ℤ) + (z : ℤ) ∈ pairSums A :=
  Finset.mem_image.mpr ⟨(y, z), Finset.mem_product.mpr ⟨hy, hz⟩, rfl⟩

theorem forward_starts_three {A : Finset ℕ} (hA : IsB3 A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (hab : a ≠ b) :
    startsThree A ((b : ℤ) - a) ((c : ℤ) - b) ((d : ℤ) - c) =
      A.image (fun z : ℕ => (a : ℤ) + (z : ℤ)) := by
  ext s
  constructor
  · intro hs
    have h := (Finset.mem_filter.mp hs).1
    rwa [forward_starts hA ha hb hc hab] at h
  · intro hs
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rwa [forward_starts hA ha hb hc hab]
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
      convert sum_mem hd hz using 1
      ring

/-- The first two reverse moves force the starting pair b+c, which becomes
c+d. A third reverse move would require a as one of these two entries. -/
theorem reverse_starts_three {A : Finset ℕ} (hA : IsB3 A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    startsThree A ((d : ℤ) - c) ((c : ℤ) - b) ((b : ℤ) - a) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hfirst, hlast⟩ := Finset.mem_filter.mp hs
  have hfirst' := hfirst
  rw [reverse_starts hA hb hc hd hbc hcd hbd] at hfirst'
  have hstart : s = (b : ℤ) + c := Finset.mem_singleton.mp hfirst'
  have hmid := (Finset.mem_filter.mp hfirst).2.2
  obtain ⟨w, hw, h⟩ := (shift_iff hA ha hb hab _).mp ⟨hmid, hlast⟩
  have hpair : c + d = a + w := by omega
  rcases pair_eq_cases (pair_sum_unique hA hc hd ha hw hpair) with h | h
  · exact hac h.1.symm
  · exact had h.2.symm

end W34ThreeLags
