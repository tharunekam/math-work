import W34Difference

/-!
# Ordered three-point correlations in the two-fold sumset of a B₃ set

If the lags come from successive differences of three distinct elements of the
set, their order determines the entire set of admissible starts. Integer lags
allow all six orderings of the three underlying elements.
-/

open W34Signed W34Difference

namespace W34OrderedPairSums

/-- Doubles are included, as in the original B₃ condition. -/
def pairSums (A : Finset ℕ) : Finset ℤ :=
  (A.product A).image fun p => (p.1 : ℤ) + (p.2 : ℤ)

/-- Starts of ordered chains in the two-fold sumset with successive lags t, u. -/
def starts (A : Finset ℕ) (t u : ℤ) : Finset ℤ :=
  (pairSums A).filter fun s => s + t ∈ pairSums A ∧ s + t + u ∈ pairSums A

private theorem sum_mem {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) :
    (x : ℤ) + (y : ℤ) ∈ pairSums A :=
  Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

private theorem split_sum {A : Finset ℕ} {s : ℤ} (hs : s ∈ pairSums A) :
    ∃ x ∈ A, ∃ y ∈ A, (x : ℤ) + (y : ℤ) = s := by
  obtain ⟨⟨x, y⟩, hp, h⟩ := Finset.mem_image.mp hs
  exact ⟨x, (Finset.mem_product.mp hp).1, y, (Finset.mem_product.mp hp).2, h⟩

/-- Moving between two pair sums by the difference y − x can only replace x by y. -/
theorem shift_iff {A : Finset ℕ} (hA : IsB3 A) {x y : ℕ} (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) (s : ℤ) :
    (s ∈ pairSums A ∧ s + ((y : ℤ) - x) ∈ pairSums A) ↔
      ∃ z ∈ A, s = (x : ℤ) + z := by
  constructor
  · rintro ⟨h₀, h₁⟩
    obtain ⟨p, hp, q, hq, hsum⟩ := split_sum h₀
    obtain ⟨r, hr, w, hw, hnext⟩ := split_sum h₁
    have hnat : p + q + y = r + w + x := by omega
    by_cases hxp : x = p
    · exact ⟨q, hq, by omega⟩
    by_cases hxq : x = q
    · exact ⟨p, hp, by omega⟩
    exact (hxy (signedTriple_unique hA hp hq hx hr hw hy hnat hxp hxq).1).elim
  · rintro ⟨z, hz, rfl⟩
    refine ⟨sum_mem hx hz, ?_⟩
    convert sum_mem hy hz using 1
    ring

/-- In the order a → b → c every translated copy of (a,b,c) starts a chain. -/
theorem forward_starts {A : Finset ℕ} (hA : IsB3 A) {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hab : a ≠ b) :
    starts A ((b : ℤ) - a) ((c : ℤ) - b) =
      A.image (fun z : ℕ => (a : ℤ) + (z : ℤ)) := by
  ext s
  constructor
  · intro hs
    obtain ⟨h₀, h₁, _⟩ := Finset.mem_filter.mp hs
    obtain ⟨z, hz, heq⟩ := (shift_iff hA ha hb hab s).mp ⟨h₀, h₁⟩
    exact Finset.mem_image.mpr ⟨z, hz, heq.symm⟩
  · intro hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hs
    refine Finset.mem_filter.mpr ⟨sum_mem ha hz, ?_, ?_⟩
    · convert sum_mem hb hz using 1
      ring
    · convert sum_mem hc hz using 1
      ring

/-- In the reverse lag order the only chain passes through the sums of the
three two-element subsets of {a,b,c}. -/
theorem reverse_starts {A : Finset ℕ} (hA : IsB3 A) {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    starts A ((c : ℤ) - b) ((b : ℤ) - a) = {(a : ℤ) + b} := by
  ext s
  constructor
  · intro hs
    obtain ⟨h₀, h₁, h₂⟩ := Finset.mem_filter.mp hs
    obtain ⟨z, hz, heq⟩ := (shift_iff hA hb hc hbc s).mp ⟨h₀, h₁⟩
    obtain ⟨w, hw, hnext⟩ :=
      (shift_iff hA ha hb hab (s + ((c : ℤ) - b))).mp ⟨h₁, h₂⟩
    have hpair : c + z = a + w := by omega
    rcases pair_eq_cases (pair_sum_unique hA hc hz ha hw hpair) with h | h
    · exact (hac h.1.symm).elim
    · apply Finset.mem_singleton.mpr
      omega
  · intro hs
    obtain rfl := Finset.mem_singleton.mp hs
    refine Finset.mem_filter.mpr ⟨sum_mem ha hb, ?_, ?_⟩
    · convert sum_mem ha hc using 1
      ring
    · convert sum_mem hb hc using 1
      ring

/-- Exact ordered correlation imbalance for every distinct triple, without averaging. -/
theorem ordered_counts {A : Finset ℕ} (hA : IsB3 A) {a b c : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (starts A ((b : ℤ) - a) ((c : ℤ) - b)).card = A.card ∧
    (starts A ((c : ℤ) - b) ((b : ℤ) - a)).card = 1 := by
  constructor
  · rw [forward_starts hA ha hb hc hab]
    apply Finset.card_image_of_injective
    intro i j h
    dsimp at h
    omega
  · rw [reverse_starts hA ha hb hc hab hbc hac, Finset.card_singleton]

end W34OrderedPairSums
