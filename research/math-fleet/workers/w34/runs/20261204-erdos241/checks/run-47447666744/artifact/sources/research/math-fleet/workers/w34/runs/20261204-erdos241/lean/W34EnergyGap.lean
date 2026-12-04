import W34PackingGap
import W34SixFiberCover

/-!
# A finite offzero sixth-energy gap for integer B3 sets

The theorem combines the actual proper-block deficit with the explicit covers of
all repeated-coordinate exceptions. It is a finite integer-label result, not the
coefficient-one asymptotic in Erdos241.erdos_241.
-/

namespace W34EnergyGap

open W34Signed W34Energy W34PackingFamily W34PackingDeficits

theorem energy6_nonzero_gap
    {A : Finset ℕ} (hB3 : IsB3 A) (hsize : 6 ≤ A.card)
    {t : ℤ} (ht : t ≠ 0) :
    (energy6 A t : ℝ) <
      (2 - 1 / 5000 : ℝ) * (A.card : ℝ) ^ 3 + 67 * (A.card : ℝ) ^ 2 := by
  let F := properBlocks A t
  have hF : F ⊆ properBlocks A t := fun _ h => h
  have hDeficit := W34PackingGap.deficit_exceeds_cubic_threshold hB3 hF hsize
  have hCover :
      ((uncoveredAtoms A F).card : ℝ) + 18 * (F.card : ℝ) =
        (A.card : ℝ) * ((A.card - 1 : ℕ) : ℝ) * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast W34PackingDeficits.uncovered_card_identity hB3 hF
  have h1 : 1 ≤ A.card := by omega
  have h2 : 2 ≤ A.card := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2] at hCover
  norm_num at hCover
  have hEnergy : (energy6 A t : ℝ) ≤
      36 * (F.card : ℝ) + 72 * (A.card : ℝ) ^ 2 := by
    dsimp only [F]
    exact_mod_cast W34SixFiberCover.energy6_le_proper_plus_exceptions hB3 ht
  have hm : (6 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hsize
  have hQuadratic : 4 * (A.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have hprod := mul_nonneg (Nat.cast_nonneg A.card)
      (show 0 ≤ (A.card : ℝ) - 4 by linarith)
    nlinarith
  nlinarith

theorem energy6_nonzero_le_gap
    {A : Finset ℕ} (hB3 : IsB3 A) (hsize : 6 ≤ A.card)
    {t : ℤ} (ht : t ≠ 0) :
    (energy6 A t : ℝ) ≤
      (2 - 1 / 5000 : ℝ) * (A.card : ℝ) ^ 3 + 67 * (A.card : ℝ) ^ 2 :=
  le_of_lt (energy6_nonzero_gap hB3 hsize ht)

end W34EnergyGap
