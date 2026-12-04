import W34RepeatedExceptions
import W34CrossExceptions

/-!
# Proper and exceptional covers of the sixth-energy fiber

Every six-tuple either orders a proper disjoint block or belongs to one of the
three explicit exceptional covers. The resulting upper bound loses only
seventy-two times the square of the ambient cardinality outside proper blocks.
-/

open scoped BigOperators

namespace W34SixFiberCover

open W34Signed W34Energy W34PackingFamily W34TripleOrderings W34SixCoordinates
open W34RepeatedExceptions W34CrossExceptions

def properCover (A : Finset ℕ) (s : ℤ) : Finset Six :=
  (properBlocks A s).biUnion blockOrderings

theorem mem_properCover
    {A : Finset ℕ} {s : ℤ} {p : Six} (hp : p ∈ sixFiber A s)
    (hP : (tripleLabels (positiveTriple p)).card = 3)
    (hQ : (tripleLabels (negativeTriple p)).card = 3)
    (hdis : Disjoint (tripleLabels (positiveTriple p))
      (tripleLabels (negativeTriple p))) :
    p ∈ properCover A s := by
  rcases mem_sixFiber_iff_triples.mp hp with ⟨hPA, hQA, hs⟩
  let P := tripleLabels (positiveTriple p)
  let Q := tripleLabels (negativeTriple p)
  let z : W34MixedTriples.Triple :=
    ⟨(positiveTriple p).2, (positiveTriple p).1⟩
  let w : W34MixedTriples.Triple :=
    ⟨(negativeTriple p).2, (negativeTriple p).1⟩
  have hz : z ∈ distinctOrderings P := by
    rcases (tripleLabels_card_three_iff _).mp hP with ⟨hab, hac, hbc⟩
    apply mem_distinctOrderings.mpr
    refine ⟨?_, ?_, ?_, Ne.symm hac, Ne.symm hbc, hab⟩ <;>
      simp [P, z, tripleLabels]
  have hw : w ∈ distinctOrderings Q := by
    rcases (tripleLabels_card_three_iff _).mp hQ with ⟨hde, hdf, hef⟩
    apply mem_distinctOrderings.mpr
    refine ⟨?_, ?_, ?_, Ne.symm hdf, Ne.symm hef, hde⟩ <;>
      simp [Q, w, tripleLabels]
  have hB : (P, Q) ∈ properBlocks A s := by
    apply mem_properBlocks.mpr
    refine ⟨hPA, hQA, hP, hQ, hdis, ?_⟩
    have hzSum := sum_of_distinctOrdering hP hz
    have hwSum := sum_of_distinctOrdering hQ hw
    dsimp only [z, w] at hzSum hwSum
    dsimp only [tripleValue] at hs
    change (((tripleLabels (positiveTriple p)).sum id : ℕ) : ℤ) -
      (((tripleLabels (negativeTriple p)).sum id : ℕ) : ℤ) = s
    omega
  have hMap : assembleSix (z, w) = p := by
    rcases p with ⟨⟨c, f⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩
    rfl
  exact Finset.mem_biUnion.mpr
    ⟨(P, Q), hB, Finset.mem_image.mpr
      ⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩, hMap⟩⟩

theorem card_properCover_le (A : Finset ℕ) (s : ℤ) :
    (properCover A s).card ≤ 36 * (properBlocks A s).card := by
  calc
    _ ≤ ∑ B ∈ properBlocks A s, (blockOrderings B).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _B ∈ properBlocks A s, 36 := by
      apply Finset.sum_le_sum
      intro B hB
      rcases mem_properBlocks.mp hB with ⟨_, _, hcP, hcQ, _, _⟩
      exact card_blockOrderings_le hcP hcQ
    _ = _ := by simp [Nat.mul_comm]

theorem sixFiber_subset_covers (A : Finset ℕ) (s : ℤ) :
    sixFiber A s ⊆
      properCover A s ∪ (positiveRepeatedCover A s ∪
        (negativeRepeatedCover A s ∪ crossCover A s)) := by
  intro p hp
  simp only [Finset.mem_union]
  by_cases hP : (tripleLabels (positiveTriple p)).card = 3
  · by_cases hQ : (tripleLabels (negativeTriple p)).card = 3
    · by_cases hdis : Disjoint (tripleLabels (positiveTriple p))
          (tripleLabels (negativeTriple p))
      · exact Or.inl (mem_properCover hp hP hQ hdis)
      · exact Or.inr (Or.inr (Or.inr (mem_crossCover_of_not_disjoint hp hdis)))
    · exact Or.inr (Or.inr (Or.inl
        (mem_negativeRepeatedCover hp ((tripleLabels_card_ne_three_iff _).mp hQ))))
  · exact Or.inr (Or.inl
      (mem_positiveRepeatedCover hp ((tripleLabels_card_ne_three_iff _).mp hP)))

theorem energy6_le_proper_plus_exceptions
    {A : Finset ℕ} (hB3 : IsB3 A) {s : ℤ} (hs : s ≠ 0) :
    energy6 A s ≤ 36 * (properBlocks A s).card + 72 * A.card ^ 2 := by
  have hCover := Finset.card_le_card (sixFiber_subset_covers A s)
  have hUnion₁ := Finset.card_union_le (properCover A s)
    (positiveRepeatedCover A s ∪ (negativeRepeatedCover A s ∪ crossCover A s))
  have hUnion₂ := Finset.card_union_le (positiveRepeatedCover A s)
    (negativeRepeatedCover A s ∪ crossCover A s)
  have hUnion₃ := Finset.card_union_le (negativeRepeatedCover A s) (crossCover A s)
  have hProper := card_properCover_le A s
  have hPositive := card_positiveRepeatedCover_le hB3 s
  have hNegative := card_negativeRepeatedCover_le hB3 s
  have hCross := card_crossCover_le hB3 hs
  change (sixFiber A s).card ≤ _
  omega

end W34SixFiberCover
