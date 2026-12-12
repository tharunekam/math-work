import E128Session82f0.D1Transfer

/- Exact conditional donor support contract; not the full Erdős 128 statement. -/
namespace E128Expected82f0
open W9061604VegaDonors
open scoped BigOperators

theorem exact_type :
    SparseOn true (fun w =>
      ImageRegion (3 : Fin 4) w ∧
      ∀ a : X → Bool,
        (∀ i j, a i = true → a j = true → ¬ donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ (9 / 25 : ℝ)) := by
  exact E128Session82f0.alternateHeavySparse


/-- The original table has exactly these four alternate-heavy rows. -/
theorem exact_rows : ∀ k : Fin 13,
    W9061604VegaDonors.rowDomain k = (3 : Fin 4) ↔
      k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by
  exact E128Session82f0.alternateHeavyRows

/-- All original hypotheses and the additional pushforward bound are explicit. -/
theorem exact_transfer
    (k : Fin 13) (hk : W9061604VegaDonors.rowDomain k = (3 : Fin 4))
    (w : W160VegaRounding.V → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : (∑ i, w i) = 1)
    (hind : ∀ I : Finset W160VegaRounding.V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ W160VegaRounding.adj x y) →
      (∑ x ∈ I, w x) < (2 / 5 : ℝ))
    (hheavy : (1 / 2 : ℝ) < ∑ p : Fin 8, w (.inl p))
    (support : ∀ i, 0 < w i → W9061604VegaDonors.active k i = true)
    (hbound : ∀ a : W9061604VegaDonors.X → Bool,
      (∀ i j, a i = true → a j = true →
        ¬ W9061604VegaDonors.donorRel true i j) →
      (∑ i, if a i then
        W160SupportLift.push (W9061604VegaDonors.image k) w i else 0)
        ≤ (9 / 25 : ℝ)) :
    ∃ (I : Finset W160VegaRounding.V) (j : W160VegaRounding.V),
      j ∉ I ∧ (∑ i ∈ I, w i) ≤ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) - (∑ i ∈ I, w i) ≤ w j ∧
      25 * W160VegaRounding.energy (W160VegaRounding.choose w I j) ≤ 1 := by
  exact E128Session82f0.alternateHeavyRow k hk w hw hn hind hheavy support hbound

end E128Expected82f0
