import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace Erdos39.Ruler

/-- The four index bounds and the orientation agree with the finite prime ruler. -/
def UniqueGaps (T : ℕ → ℕ) (p : ℕ) : Prop :=
  ∀ {x y u v : ℕ}, x < p → y < p → u < p → v < p →
    T y < T x → T v < T u → T x - T y = T u - T v → x = u ∧ y = v

/-- Offset i in the run starting at s, with its first mark moved to L. -/
def placed (T : ℕ → ℕ) (s L i : ℕ) : ℕ :=
  L + (T (s + i) - T s)

def block (T : ℕ → ℕ) (s n L : ℕ) : Finset ℕ :=
  (Finset.range n).image (placed T s L)

private theorem base_le {T : ℕ → ℕ} (hm : StrictMono T) (s i : ℕ) :
    T s ≤ T (s + i) := hm.monotone (by omega)

theorem placed_strictMono {T : ℕ → ℕ} (hm : StrictMono T) (s L : ℕ) :
    StrictMono (placed T s L) := by
  intro a b hab
  have h := hm (show s + a < s + b by omega)
  have ha := base_le hm s a
  have hb := base_le hm s b
  unfold placed
  omega

theorem card_block {T : ℕ → ℕ} (hm : StrictMono T) (s n L : ℕ) :
    (block T s n L).card = n := by
  unfold block
  rw [Finset.card_image_of_injective _ (placed_strictMono hm s L).injective, Finset.card_range]

theorem block_subset {T : ℕ → ℕ} (hm : StrictMono T) {s n L : ℕ}
    (hspan : T (s + (n - 1)) - T s < L) :
    block T s n L ⊆ Finset.Ico L (2 * L) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := Finset.mem_range.mp hi
  have hup := hm.monotone (show s + i ≤ s + (n - 1) by omega)
  have hlow := base_le hm s i
  unfold placed
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

private theorem original_endpoints {T : ℕ → ℕ} {p : ℕ}
    (hm : StrictMono T) (hg : UniqueGaps T p) {s t L M a b u v : ℕ}
    (ha : s + a < p) (hb : s + b < p) (hu : t + u < p) (hv : t + v < p)
    (hab : placed T s L b < placed T s L a)
    (huv : placed T t M v < placed T t M u)
    (he : placed T s L a - placed T s L b = placed T t M u - placed T t M v) :
    s + a = t + u ∧ s + b = t + v := by
  have hsa := base_le hm s a
  have hsb := base_le hm s b
  have htu := base_le hm t u
  have htv := base_le hm t v
  unfold placed at hab huv he
  exact hg ha hb hu hv (by omega) (by omega) (by omega)

private theorem run_positive_gap {T : ℕ → ℕ} {p : ℕ}
    (hm : StrictMono T) (hg : UniqueGaps T p) {s n L : ℕ} (hsize : s + n ≤ p)
    {a b u v : ℕ} (ha : a ∈ block T s n L) (hb : b ∈ block T s n L)
    (hu : u ∈ block T s n L) (hv : v ∈ block T s n L)
    (hab : b < a) (huv : v < u) (he : a - b = u - v) :
    a = u ∧ b = v := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have hl' := Finset.mem_range.mp hl
  obtain ⟨hik, hjl⟩ := original_endpoints hm hg
    (by omega) (by omega) (by omega) (by omega) hab huv he
  have hik' : i = k := by omega
  have hjl' : j = l := by omega
  subst k
  subst l
  exact ⟨rfl, rfl⟩

theorem block_isSidon {T : ℕ → ℕ} {p : ℕ}
    (hm : StrictMono T) (hg : UniqueGaps T p) {s n L : ℕ} (hsize : s + n ≤ p) :
    IsSidon (block T s n L : Set ℕ) := by
  intro i hi j hj k hk l hl hsum
  by_cases hij : i = j
  · exact Or.inl ⟨hij, by omega⟩
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · obtain ⟨hjk, hil⟩ := run_positive_gap hm hg hsize hj hi hk hl hlt (by omega) (by omega)
      exact Or.inr ⟨hil, hjk.symm⟩
    · obtain ⟨hil, hjk⟩ := run_positive_gap hm hg hsize hi hj hl hk hgt (by omega) (by omega)
      exact Or.inr ⟨hil, hjk.symm⟩

/-- Earlier and later index runs from the same ruler have disjoint sets of
positive differences, regardless of the two placements. -/
theorem ordered_blocks_gap_ne {T : ℕ → ℕ} {p : ℕ}
    (hm : StrictMono T) (hg : UniqueGaps T p) {s n t m L M : ℕ}
    (horder : s + n ≤ t) (hsize : t + m ≤ p)
    {a b u v : ℕ} (ha : a ∈ block T s n L) (hb : b ∈ block T s n L)
    (hu : u ∈ block T t m M) (hv : v ∈ block T t m M)
    (hab : b < a) (huv : v < u) : a - b ≠ u - v := by
  intro he
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hv
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hk' := Finset.mem_range.mp hk
  have hl' := Finset.mem_range.mp hl
  obtain ⟨hik, _⟩ := original_endpoints hm hg
    (by omega) (by omega) (by omega) (by omega) hab huv he
  omega

theorem dyadic_block_certificate {T : ℕ → ℕ} {p : ℕ}
    (hm : StrictMono T) (hg : UniqueGaps T p) (s n j k : ℕ)
    (hsize : s + n ≤ p) (hspan : T (s + (n - 1)) - T s < 2 ^ j) (htarget : k ≤ n) :
    let B := block T s n (2 ^ j)
    B ⊆ Finset.Ico (2 ^ j) (2 ^ (j + 1)) ∧ B.card = n ∧ k ≤ B.card ∧
      IsSidon (B : Set ℕ) := by
  dsimp only
  have hc := card_block hm s n (2 ^ j)
  refine ⟨?_, hc, by omega, block_isSidon hm hg hsize⟩
  simpa only [pow_succ, Nat.mul_comm (2 ^ j) 2] using block_subset hm hspan

/-- Translating a run preserves the upper bound furnished by its endpoint span. -/
theorem block_gap_le_span {T : ℕ → ℕ} (hm : StrictMono T) {s n L a b : ℕ}
    (ha : a ∈ block T s n L) (hb : b ∈ block T s n L) :
    b - a ≤ T (s + (n - 1)) - T s := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  have hu := hm.monotone (show s + j ≤ s + (n - 1) by omega)
  have hl := base_le hm s j
  unfold placed
  omega

/-- A lower bound on adjacent ruler spacings controls every positive difference
in a translated run. Only adjacent spacings in the finite ruler are required. -/
theorem block_gap_gt {T : ℕ → ℕ} (hm : StrictMono T) {p W s n L a b : ℕ}
    (hstep : ∀ i, i + 1 < p → T i + W < T (i + 1))
    (hsize : s + n ≤ p) (ha : a ∈ block T s n L) (hb : b ∈ block T s n L)
    (hab : a < b) : W < b - a := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have hj' := Finset.mem_range.mp hj
  have hij : i < j := by
    by_contra h
    have hn := (placed_strictMono hm s L).monotone (show j ≤ i by omega)
    omega
  have step := hstep (s + i) (by omega)
  have hup := hm.monotone (show s + i + 1 ≤ s + j by omega)
  have h1 := base_le hm s i
  have h2 := base_le hm s j
  unfold placed
  omega

/-- An earlier ruler of bounded span and a later ruler whose adjacent gaps
exceed that span give disjoint positive differences across the two bands. -/
theorem interband_gap_ne {T U : ℕ → ℕ} (hT : StrictMono T) (hU : StrictMono U)
    {p W s n L t m M a b c d : ℕ}
    (hdiam : T (s + (n - 1)) - T s ≤ W)
    (hstep : ∀ i, i + 1 < p → U i + W < U (i + 1)) (hsize : t + m ≤ p)
    (ha : a ∈ block T s n L) (hb : b ∈ block T s n L)
    (hc : c ∈ block U t m M) (hd : d ∈ block U t m M) (hcd : c < d) :
    b - a ≠ d - c := by
  have hsmall := (block_gap_le_span hT ha hb).trans hdiam
  have hlarge := block_gap_gt hU hstep hsize hc hd hcd
  omega

end Erdos39.Ruler
