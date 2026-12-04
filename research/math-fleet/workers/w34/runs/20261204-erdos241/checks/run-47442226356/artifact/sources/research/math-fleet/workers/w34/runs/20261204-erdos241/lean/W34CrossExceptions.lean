import W34SixCoordinates
import W34R4Sharp

/-!
# Covers of shared positive and negative coordinates

A chosen shared coordinate cancels from the six-term equation, leaving one
ambient label and an ordered four-term fiber. Nine possible positions give the
quadratic exceptional bound at every nonzero shift.
-/

open scoped BigOperators

namespace W34CrossExceptions

open W34Signed W34Energy W34R4Interval W34R4Difference W34TripleOrderings W34SixCoordinates

abbrev CrossCandidate := ℕ × Quad

def crossSource (A : Finset ℕ) (s : ℤ) : Finset CrossCandidate :=
  A ×ˢ quadFiber A s

def crossMap (ij : Fin 3 × Fin 3) (q : CrossCandidate) : Six :=
  fromTriples (insertCoordinate ij.1 q.1 q.2.1)
    (insertCoordinate ij.2 q.1 q.2.2)

def crossCover (A : Finset ℕ) (s : ℤ) : Finset Six :=
  Finset.univ.biUnion (fun ij : Fin 3 × Fin 3 =>
    (crossSource A s).image (crossMap ij))

theorem r4_nonzero_le_four_card
    {A : Finset ℕ} (hB3 : IsB3 A) {s : ℤ} (hs : s ≠ 0) :
    r4 A s ≤ 4 * A.card := by
  by_cases hD : s ∈ W34Difference.differenceSet A
  · rw [r4_of_mem_difference hB3 hD hs]
    omega
  · have h := W34R4Sharp.r4_le_twice_card hB3 hD
    omega

theorem card_crossSource_le
    {A : Finset ℕ} (hB3 : IsB3 A) {s : ℤ} (hs : s ≠ 0) :
    (crossSource A s).card ≤ 4 * A.card ^ 2 := by
  change (A ×ˢ quadFiber A s).card ≤ _
  rw [Finset.card_product]
  change A.card * r4 A s ≤ _
  calc
    _ ≤ A.card * (4 * A.card) :=
      Nat.mul_le_mul_left A.card (r4_nonzero_le_four_card hB3 hs)
    _ = _ := by ring

theorem card_crossCover_le
    {A : Finset ℕ} (hB3 : IsB3 A) {s : ℤ} (hs : s ≠ 0) :
    (crossCover A s).card ≤ 36 * A.card ^ 2 := by
  calc
    _ ≤ 9 * (crossSource A s).card := by
      simpa [crossCover] using
        card_biUnion_image_le (Finset.univ : Finset (Fin 3 × Fin 3))
          (crossSource A s) crossMap
    _ ≤ 9 * (4 * A.card ^ 2) :=
      Nat.mul_le_mul_left 9 (card_crossSource_le hB3 hs)
    _ = _ := by ring

theorem mem_crossCover_of_coordinate_eq
    {A : Finset ℕ} {s : ℤ} {p : Six} (hp : p ∈ sixFiber A s)
    (i j : Fin 3)
    (hij : coordinate (positiveTriple p) i = coordinate (negativeTriple p) j) :
    p ∈ crossCover A s := by
  rcases mem_sixFiber_iff_triples.mp hp with ⟨hP, hQ, hsum⟩
  rcases coordinate_and_remaining_mem hP i with ⟨hx, ha, hb⟩
  rcases coordinate_and_remaining_mem hQ j with ⟨_, hd, he⟩
  let q : CrossCandidate :=
    (coordinate (positiveTriple p) i,
      (remainingPair (positiveTriple p) i, remainingPair (negativeTriple p) j))
  have hq : q ∈ crossSource A s := by
    apply Finset.mem_product.mpr
    refine ⟨hx, ?_⟩
    apply mem_quadFiber.mpr
    refine ⟨ha, hb, hd, he, ?_⟩
    have hPsum := value_coordinate_remaining (positiveTriple p) i
    have hQsum := value_coordinate_remaining (negativeTriple p) j
    dsimp only [q]
    omega
  have hMap : crossMap (i, j) q = p := by
    dsimp only [crossMap, q]
    have hNeg :
        insertCoordinate j (coordinate (positiveTriple p) i)
          (remainingPair (negativeTriple p) j) = negativeTriple p := by
      rw [hij]
      exact insert_coordinate_remaining _ _
    rw [insert_coordinate_remaining, hNeg, fromTriples_positive_negative]
  exact Finset.mem_biUnion.mpr
    ⟨(i, j), Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, hMap⟩⟩

theorem mem_crossCover_of_not_disjoint
    {A : Finset ℕ} {s : ℤ} {p : Six} (hp : p ∈ sixFiber A s)
    (hdis : ¬ Disjoint (tripleLabels (positiveTriple p))
      (tripleLabels (negativeTriple p))) :
    p ∈ crossCover A s := by
  classical
  have hex : ∃ x, x ∈ tripleLabels (positiveTriple p) ∧
      x ∈ tripleLabels (negativeTriple p) := by
    by_contra hnone
    apply hdis
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hnone ⟨x, hx, hy⟩
  rcases hex with ⟨x, hx, hy⟩
  rcases (mem_tripleLabels_iff _ _).mp hx with ⟨i, hi⟩
  rcases (mem_tripleLabels_iff _ _).mp hy with ⟨j, hj⟩
  exact mem_crossCover_of_coordinate_eq hp i j (hi.trans hj.symm)

end W34CrossExceptions
