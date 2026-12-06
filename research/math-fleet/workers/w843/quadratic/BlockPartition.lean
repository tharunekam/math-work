import BlockShell

/-! A disjoint dyadic partition of all odd primes, with the explicit polynomial cutoff. -/

namespace Fleet687.Bonferroni

open Finset Nat Fleet687.DyadicWheel

/-- Successive endpoints 2, 4, 16, 256, ... of the prime blocks. -/
def blockScale (j : ℕ) : ℕ := 2^(2^j)

/-- The jth block of primes, truncated at the actual cutoff. -/
def scaleBlock (x j : ℕ) : Finset ℕ :=
  (tail (blockScale j) (blockScale (j+1))).filter (fun p => p ≤ x)

/-- Characterization including both endpoints and the cutoff. -/
theorem mem_scaleBlock {x j p : ℕ} : p ∈ scaleBlock x j ↔
    p.Prime ∧ blockScale j < p ∧ p ≤ blockScale (j+1) ∧ p ≤ x := by
  change (p ∈ ((primesLE (blockScale (j+1))).filter (fun p => blockScale j < p)).filter
    (fun p => p ≤ x)) ↔ _
  simp only [mem_filter, mem_primesLE]
  tauto

private theorem scale_mono : Monotone blockScale := by
  intro a b hab
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hab)

/-- The accumulated blocks, together with the prime 2, exhaust precisely the
primes below both the actual cutoff and the last dyadic boundary. -/
theorem prime_block_partition (x m : ℕ) (hx : 2 ≤ x) :
    ({2} : Finset ℕ) ∪ (range m).biUnion (scaleBlock x) =
      (primesLE x).filter (fun p => p ≤ blockScale m) := by
  induction m with
  | zero =>
    ext p
    simp only [range_zero, biUnion_empty, union_empty, mem_singleton, mem_filter, mem_primesLE]
    change p = 2 ↔ (p ≤ x ∧ p.Prime) ∧ p ≤ 2
    constructor
    · rintro rfl
      exact ⟨⟨hx, Nat.prime_two⟩, le_rfl⟩
    · rintro ⟨⟨_, prime⟩, bound⟩
      exact Nat.le_antisymm bound prime.two_le
  | succ m ih =>
    have step : (range (m+1)).biUnion (scaleBlock x) =
        (range m).biUnion (scaleBlock x) ∪ scaleBlock x m := by
      rw [Finset.range_add_one, biUnion_insert, union_comm]
    rw [step, ← union_assoc, ih]
    ext p
    have mono : blockScale m ≤ blockScale (m+1) := scale_mono (Nat.le_succ m)
    by_cases prime : p.Prime
    · simp only [mem_union, mem_filter, mem_primesLE, mem_scaleBlock, prime, and_true, true_and]
      constructor
      · rintro (⟨cutoff, old⟩ | ⟨_, bound, cutoff⟩)
        · exact ⟨cutoff, old.trans mono⟩
        · exact ⟨cutoff, bound⟩
      · rintro ⟨cutoff, bound⟩
        rcases le_or_gt p (blockScale m) with old | above
        · exact Or.inl ⟨cutoff, old⟩
        · exact Or.inr ⟨above, bound, cutoff⟩
    · simp [mem_scaleBlock, mem_primesLE, prime]

/-- No prime belongs to two different blocks. -/
theorem scaleBlock_disjoint (x : ℕ) {i j : ℕ} (distinct : i ≠ j) :
    Disjoint (scaleBlock x i) (scaleBlock x j) := by
  apply Finset.disjoint_left.mpr
  intro p left right
  obtain ⟨_, loI, hiI, _⟩ := mem_scaleBlock.mp left
  obtain ⟨_, loJ, hiJ, _⟩ := mem_scaleBlock.mp right
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact (not_lt_of_ge (hiI.trans (scale_mono lt))) loJ
  · exact (not_lt_of_ge (hiJ.trans (scale_mono gt))) loI

/-- One explicit choice of the number of blocks puts the final dyadic cutoff
between x and (2x)^2, including exact powers of two. -/
theorem canonical_block_window (x : ℕ) (hx : 2 ≤ x) :
    let m := (x.log2+1).log2+1
    x ≤ blockScale m ∧ blockScale m ≤ (2*x)^2 := by
  let A := x.log2+1
  let m := A.log2+1
  have xlow : x ≤ 2^A := Nat.le_of_lt Nat.lt_log2_self
  have Alow : A ≤ 2^m := Nat.le_of_lt Nat.lt_log2_self
  have Abase : 2^A.log2 ≤ A := Nat.log2_self_le (by dsimp [A]; omega)
  have xbase : 2^x.log2 ≤ x := Nat.log2_self_le (by omega)
  have Mbound : 2^m ≤ 2*A := by
    dsimp only [m]
    rw [pow_succ]
    omega
  have dyadic : 2^A ≤ 2*x := by
    dsimp only [A]
    rw [pow_succ]
    omega
  change x ≤ 2^(2^m) ∧ 2^(2^m) ≤ (2*x)^2
  constructor
  · exact xlow.trans (Nat.pow_le_pow_right (by decide) Alow)
  · calc
      _ ≤ 2^(2*A) := Nat.pow_le_pow_right (by decide) Mbound
      _ = (2^A)^2 := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ (2*x)^2 := Nat.pow_le_pow_left dyadic 2

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.mem_scaleBlock
#print axioms Fleet687.Bonferroni.prime_block_partition
#print axioms Fleet687.Bonferroni.scaleBlock_disjoint
#print axioms Fleet687.Bonferroni.canonical_block_window
