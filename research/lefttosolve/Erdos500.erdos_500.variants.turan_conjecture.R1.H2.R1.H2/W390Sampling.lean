import Mathlib

namespace W390Sampling

/-- The samples of size `t` containing at least one member of `B`. -/
def badSamples {n : ℕ} (t : ℕ) (B : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard t).filter (fun T => ∃ S ∈ B, S ⊆ T)

/-- A fixed set of four vertices lies in exactly `(n-4).choose (t-4)` samples. -/
theorem card_samples_containing_four {n t : ℕ} (ht : 4 ≤ t) (S : Finset (Fin n))
    (hS : S.card = 4) :
    (((Finset.univ : Finset (Fin n)).powersetCard t).filter (S ⊆ ·)).card =
      (n - 4).choose (t - 4) := by
  simpa only [Finset.card_univ, Fintype.card_fin, hS] using
    Finset.card_filter_powersetCard_subset S Finset.univ t (Finset.subset_univ S)
      (show S.card ≤ t by omega)

/-- A union bound over the forbidden four-sets in the host. -/
theorem card_badSamples_le {n t : ℕ} (ht : 4 ≤ t) (B : Finset (Finset (Fin n)))
    (hB : B ⊆ (Finset.univ : Finset (Fin n)).powersetCard 4) :
    (badSamples t B).card ≤ B.card * (n - 4).choose (t - 4) := by
  classical
  let samples := (Finset.univ : Finset (Fin n)).powersetCard t
  let extensions := fun S : Finset (Fin n) => samples.filter (S ⊆ ·)
  have hcover : badSamples t B ⊆ B.biUnion extensions := by
    intro T hT
    obtain ⟨hsample, S, hSB, hST⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_biUnion.mpr ⟨S, hSB, Finset.mem_filter.mpr ⟨hsample, hST⟩⟩
  calc
    (badSamples t B).card ≤ (B.biUnion extensions).card := Finset.card_le_card hcover
    _ ≤ ∑ S ∈ B, (extensions S).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ B, (n - 4).choose (t - 4) := by
      apply Finset.sum_congr rfl
      intro S hS
      exact card_samples_containing_four ht S (Finset.mem_powersetCard.mp (hB hS)).2
    _ = B.card * (n - 4).choose (t - 4) := by simp

/-- After normalization, the bad sample proportion is at most `t.choose 4` times
the bad four-set proportion. The natural-number form also holds when `t > n`. -/
theorem badSamples_sampling_bound {n t : ℕ} (ht : 4 ≤ t)
    (B : Finset (Finset (Fin n)))
    (hB : B ⊆ (Finset.univ : Finset (Fin n)).powersetCard 4) :
    (badSamples t B).card * n.choose 4 ≤ B.card * t.choose 4 * n.choose t := by
  calc
    (badSamples t B).card * n.choose 4 ≤
        (B.card * (n - 4).choose (t - 4)) * n.choose 4 :=
      Nat.mul_le_mul_right _ (card_badSamples_le ht B hB)
    _ = B.card * (n.choose 4 * (n - 4).choose (t - 4)) := by ac_rfl
    _ = B.card * (n.choose t * t.choose 4) := by
      rw [Nat.choose_mul (n := n) ht]
    _ = B.card * t.choose 4 * n.choose t := by ac_rfl

end W390Sampling
