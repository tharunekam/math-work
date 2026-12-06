import BandNumbers
import PrimeBlocks
import RulerBlocks
import SeedBlocks

/-!
# A finite version of the polynomial-envelope block hypothesis for Erdős 39

The blocks have the prescribed cardinality through scale 113. Each comparison
of positive differences uses one pair of points from each of two blocks.
-/

namespace Erdos39.Finite113

open BandNumbers

private def largeBlock (j : ℕ) : Finset ℕ :=
  Ruler.block (SidonPrimeBlocks.encode (modulus j)) (offset j) (count j) (2 ^ j)

def points (j : ℕ) : Finset ℕ :=
  if h : j < 23 then Seed.points ⟨j, h⟩ else largeBlock j

private theorem mono (j : ℕ) : StrictMono (SidonPrimeBlocks.encode (modulus j)) :=
  SidonPrimeBlocks.encode_strictMono (by have := seed_clearance j; omega)

private theorem unique (j : ℕ) :
    Ruler.UniqueGaps (SidonPrimeBlocks.encode (modulus j)) (modulus j) := by
  letI : Fact (modulus j).Prime := ⟨prime_modulus j⟩
  intro x y u v hx hy hu hv hxy huv he
  exact SidonPrimeBlocks.positiveDifference (p := modulus j) (by have := seed_clearance j; omega)
    hx hy hu hv hxy huv he

private theorem large_spec {j : ℕ} (hlo : 23 ≤ j) (hhi : j ≤ 113) :
    largeBlock j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧
    IsSidon (largeBlock j : Set ℕ) ∧
    2 ^ j ≤ (largeBlock j).card ^ 2 * (j + 2) ^ 4 := by
  obtain ⟨_, _, htarget, hindex, hspan, _⟩ := row_bounds j hlo hhi
  change SidonPrimeBlocks.encode (modulus j) (offset j + (count j - 1)) -
    SidonPrimeBlocks.encode (modulus j) (offset j) < 2 ^ j at hspan
  obtain ⟨hin, hcard, _, hsidon⟩ :=
    Ruler.dyadic_block_certificate (mono j) (unique j) (offset j) (count j) j (count j)
      hindex hspan (le_refl _)
  change (largeBlock j).card = count j at hcard
  refine ⟨hin, hsidon, ?_⟩
  rw [hcard]
  exact htarget

private theorem small_gap {j a b : ℕ} (hj : j < 23)
    (ha : a ∈ points j) (hb : b ∈ points j) : a - b ≤ 29 := by
  simp only [points, dif_pos hj] at ha hb
  exact Seed.seed_gap_le ⟨j, hj⟩ hb ha

private theorem large_gap_bounds {j a b : ℕ} (hlo : 23 ≤ j) (hhi : j ≤ 113)
    (ha : a ∈ largeBlock j) (hb : b ∈ largeBlock j) (hab : b < a) :
    modulus j < a - b ∧ a - b ≤ diameterBound j := by
  obtain ⟨_, _, _, hidx, _, hspan⟩ := row_bounds j hlo hhi
  change SidonPrimeBlocks.encode (modulus j) (offset j + (count j - 1)) -
    SidonPrimeBlocks.encode (modulus j) (offset j) ≤ diameterBound j at hspan
  constructor
  · refine Ruler.block_gap_gt (p := modulus j) (W := modulus j) (mono j) ?_ hidx hb ha hab
    intro i _
    exact SidonPrimeBlocks.encode_gap (p := modulus j)
      (by have := seed_clearance j; omega) (Nat.lt_succ_self i)
  · exact (Ruler.block_gap_le_span (mono j) hb ha).trans hspan

theorem scale_spec {j : ℕ} (hj : j ≤ 113) :
    points j ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧ IsSidon (points j : Set ℕ) ∧
    2 ^ j ≤ (points j).card ^ 2 * (j + 2) ^ 4 := by
  by_cases hs : j < 23
  · simp only [points, dif_pos hs]
    let i : Fin 23 := ⟨j, hs⟩
    exact ⟨Seed.points_subset i, Seed.points_isSidon i, (Seed.points_size i).2.2⟩
  · simpa only [points, dif_neg hs] using large_spec (by omega : 23 ≤ j) hj

theorem different_scales {i j a b u v : ℕ} (hij : i < j) (hj : j ≤ 113)
    (ha : a ∈ points i) (hb : b ∈ points i) (hu : u ∈ points j) (hv : v ∈ points j)
    (hab : b < a) (huv : v < u) : a - b ≠ u - v := by
  by_cases hs : j < 23
  · have hi : i < 23 := by omega
    simp only [points, dif_pos hi] at ha hb
    simp only [points, dif_pos hs] at hu hv
    have hne : (⟨i, hi⟩ : Fin 23) ≠ ⟨j, hs⟩ := by
      intro he
      have hval := congrArg Fin.val he
      change i = j at hval
      omega
    exact Seed.seed_gap_ne hne hb ha hv hu hab huv
  simp only [points, dif_neg hs] at hu hv
  have hlarge := (large_gap_bounds (by omega : 23 ≤ j) hj hu hv huv).1
  by_cases hi : i < 23
  · have hsmall := small_gap hi ha hb
    have hsep := seed_clearance j
    omega
  simp only [points, dif_neg hi] at ha hb
  by_cases heq : modulus i = modulus j
  · unfold largeBlock at ha hb hu hv
    rw [heq] at ha hb
    exact Ruler.ordered_blocks_gap_ne (mono j) (unique j)
      (same_band_order i (by omega) j hij hj heq)
      (row_bounds j (by omega) hj).2.2.2.1 ha hb hu hv hab huv
  · have hsmall := (large_gap_bounds (by omega : 23 ≤ i) (by omega : i ≤ 113) ha hb hab).2
    have hsep := earlier_band_clearance hij heq
    omega

/-- The four clauses of the registered dyadic-block hypothesis on its first 114 scales. -/
theorem finite_polynomial_envelope :
    ∃ B : Fin 114 → Finset ℕ,
      (∀ j, B j ⊆ Finset.Ico (2 ^ j.val) (2 ^ (j.val + 1))) ∧
      (∀ j, IsSidon (B j : Set ℕ)) ∧
      (∀ j, 2 ^ j.val ≤ (B j).card ^ 2 * (j.val + 2) ^ 4) ∧
      ∀ i j, i < j → ∀ a ∈ B i, ∀ b ∈ B i, ∀ u ∈ B j, ∀ v ∈ B j,
        b < a → v < u → a - b ≠ u - v := by
  refine ⟨fun j => points j.val, ?_, ?_, ?_, ?_⟩
  · intro j
    exact (scale_spec (Nat.le_of_lt_succ j.isLt)).1
  · intro j
    exact (scale_spec (Nat.le_of_lt_succ j.isLt)).2.1
  · intro j
    exact (scale_spec (Nat.le_of_lt_succ j.isLt)).2.2
  · intro i j hij a ha b hb u hu v hv hab huv
    exact different_scales (show i.val < j.val from hij) (Nat.le_of_lt_succ j.isLt)
      ha hb hu hv hab huv

end Erdos39.Finite113
