import Mathlib

/-! Soundness of the integer convolution used to count differences of a finite set. -/

open scoped BigOperators

namespace W96PackedGaps

/-- The source and reflected source polynomials, evaluated at the integer base. -/
def forward (S : Finset ℕ) (B : ℕ) : ℕ := ∑ s ∈ S, B ^ s

def backward (S : Finset ℕ) (M B : ℕ) : ℕ := ∑ t ∈ S, B ^ (M - t)

/-- Ordered pairs contributing to the coefficient of index `k`. -/
def fiber (S : Finset ℕ) (M k : ℕ) : Finset (ℕ × ℕ) :=
  (S.product S).filter fun p => p.1 + (M - p.2) = k

/-- Fixing the second coordinate determines the first one in any coefficient. -/
theorem fiber_card_le (S : Finset ℕ) (M k : ℕ) : (fiber S M k).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · rintro ⟨s, t⟩ hst ⟨u, v⟩ huv htv
    have hs := (Finset.mem_filter.mp hst).2
    have hu := (Finset.mem_filter.mp huv).2
    change t = v at htv
    change s + (M - t) = k at hs
    change u + (M - v) = k at hu
    have hsu : s = u := by omega
    exact Prod.ext hsu htv

private theorem head_tail_sum (B : ℕ) (c : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), c i * B ^ i) =
      c 0 + B * ∑ i ∈ Finset.range n, c (i + 1) * B ^ i := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_assoc, mul_comm, add_comm]

/-- Reading one digit commutes with evaluation of an arbitrary carry-free coefficient vector. -/
theorem digit_sum_range (B : ℕ) (hB : 0 < B) (c : ℕ → ℕ) (hc : ∀ i, c i < B)
    (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, c i * B ^ i) / B ^ k % B = c k := by
  induction k generalizing n c with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [head_tail_sum]
      simp [Nat.add_mod, Nat.mod_eq_of_lt (hc 0)]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [head_tail_sum, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hc 0), zero_add]
      exact ih (fun i => c (i + 1)) (fun i => hc (i + 1)) n (by omega)

/-- Coefficient grouping of the product. `L` may be any cutoff above all exponents. -/
theorem convolution_expansion (S : Finset ℕ) (M B L : ℕ) (hM : ∀ x ∈ S, x ≤ M)
    (hL : 2 * M < L) :
    forward S B * backward S M B =
      ∑ k ∈ Finset.range L, (fiber S M k).card * B ^ k := by
  let exponent : ℕ × ℕ → ℕ := fun p => p.1 + (M - p.2)
  have hmap : ∀ p ∈ S.product S, exponent p ∈ Finset.range L := by
    intro p hp
    have hx := hM p.1 (Finset.mem_product.mp hp).1
    apply Finset.mem_range.mpr
    dsimp [exponent]
    omega
  calc
    forward S B * backward S M B = ∑ p ∈ S.product S, B ^ exponent p := by
      simp only [forward, backward, Finset.sum_mul_sum, exponent, pow_add]
      exact (Finset.sum_product' S S (fun i j => B ^ i * B ^ (M - j))).symm
    _ = ∑ k ∈ Finset.range L, ∑ _p ∈ (S.product S).filter (fun p => exponent p = k), B ^ k :=
      (Finset.sum_fiberwise_of_maps_to' hmap (fun k => B ^ k)).symm
    _ = _ := by simp [fiber, exponent]

/-- The digit at `M + d` counts exactly the ordered representations `s = t + d`.
The statement works for every `d`, including zero and indices beyond the maximum. -/
theorem digit_eq_gap_card (S : Finset ℕ) (M B d : ℕ) (hM : ∀ x ∈ S, x ≤ M)
    (hB : S.card < B) :
    (forward S B * backward S M B) / B ^ (M + d) % B =
      ((S.product S).filter (fun p => p.1 = p.2 + d)).card := by
  let L := 2 * M + d + 1
  rw [convolution_expansion S M B L hM (by dsimp [L]; omega),
    digit_sum_range B (by omega) (fun k => (fiber S M k).card)
      (fun k => lt_of_le_of_lt (fiber_card_le S M k) hB) L (M + d) (by dsimp [L]; omega)]
  apply congrArg Finset.card
  ext p
  simp only [fiber, Finset.mem_filter]
  constructor
  · rintro ⟨hp, he⟩
    have ht := hM p.2 (Finset.mem_product.mp hp).2
    exact ⟨hp, by omega⟩
  · rintro ⟨hp, he⟩
    have ht := hM p.2 (Finset.mem_product.mp hp).2
    exact ⟨hp, by omega⟩

/-- If every positive digit through `2*M` is at most one, every positive difference has
at most one ordered representation in the finite set. -/
theorem unique_gap_of_digit_le_one (S : Finset ℕ) (M B : ℕ) (hM : ∀ x ∈ S, x ≤ M)
    (hB : S.card < B)
    (hdigits : ∀ d, 0 < d → d ≤ M → (forward S B * backward S M B) / B ^ (M + d) % B ≤ 1)
    {u v x y : ℕ} (hu : u ∈ S) (hv : v ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hvu : v < u) (hyx : y < x) (he : u - v = x - y) : (u, v) = (x, y) := by
  let d := u - v
  have huM := hM u hu
  have h := hdigits d (by dsimp [d]; omega) (by dsimp [d]; omega)
  rw [digit_eq_gap_card S M B d hM hB] at h
  apply Finset.card_le_one_iff.mp h
  · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hu hv, by change u = v + d; dsimp [d]; omega⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product hx hy, by change x = y + d; dsimp [d]; omega⟩

end W96PackedGaps
