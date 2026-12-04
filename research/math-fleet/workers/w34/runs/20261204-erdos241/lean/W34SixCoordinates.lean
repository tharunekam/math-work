import W34TripleOrderings

/-!
# Coordinate maps for ordered six-tuples

The maps in this module expose the positive and negative triples, choose one of
three coordinates, and reconstruct the triple from that coordinate and the other
two. They support exact covers of repeated-coordinate exceptional solutions.
-/

open scoped BigOperators

namespace W34SixCoordinates

open W34Energy W34TripleOrderings

def positiveTriple (p : Six) : OrderedTriple := (p.2.1, p.1.1)
def negativeTriple (p : Six) : OrderedTriple := (p.2.2, p.1.2)
def fromTriples (p q : OrderedTriple) : Six := ⟨(p.2, q.2), (p.1, q.1)⟩
def tripleValue (p : OrderedTriple) : ℤ :=
  (p.1.1 : ℤ) + (p.1.2 : ℤ) + (p.2 : ℤ)
def tripleLabels (p : OrderedTriple) : Finset ℕ := {p.1.1, p.1.2, p.2}

def coordinate (p : OrderedTriple) (i : Fin 3) : ℕ :=
  if i = 0 then p.1.1 else if i = 1 then p.1.2 else p.2

def remainingPair (p : OrderedTriple) (i : Fin 3) : ℕ × ℕ :=
  if i = 0 then (p.1.2, p.2) else
    if i = 1 then (p.1.1, p.2) else p.1

def insertCoordinate (i : Fin 3) (x : ℕ) (p : ℕ × ℕ) : OrderedTriple :=
  if i = 0 then ((x, p.1), p.2) else
    if i = 1 then ((p.1, x), p.2) else (p, x)

theorem fromTriples_positive_negative (p : Six) :
    fromTriples (positiveTriple p) (negativeTriple p) = p := by
  rcases p with ⟨⟨c, f⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩
  rfl

theorem insert_coordinate_remaining (p : OrderedTriple) (i : Fin 3) :
    insertCoordinate i (coordinate p i) (remainingPair p i) = p := by
  fin_cases i <;> rfl

theorem value_coordinate_remaining (p : OrderedTriple) (i : Fin 3) :
    tripleValue p =
      (coordinate p i : ℤ) + ((remainingPair p i).1 : ℤ) +
        ((remainingPair p i).2 : ℤ) := by
  fin_cases i <;> simp [tripleValue, coordinate, remainingPair] <;> omega

theorem mem_tripleLabels_iff (p : OrderedTriple) (x : ℕ) :
    x ∈ tripleLabels p ↔ ∃ i : Fin 3, coordinate p i = x := by
  constructor
  · intro hx
    simp only [tripleLabels, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · exact ⟨0, by simpa [coordinate] using hx.symm⟩
    · exact ⟨1, by simpa [coordinate] using hx.symm⟩
    · exact ⟨2, by simpa [coordinate] using hx.symm⟩
  · rintro ⟨i, hi⟩
    fin_cases i <;> simp [coordinate] at hi <;>
      simp [tripleLabels, ← hi]

theorem tripleLabels_subset_iff {A : Finset ℕ} {p : OrderedTriple} :
    tripleLabels p ⊆ A ↔ p.1.1 ∈ A ∧ p.1.2 ∈ A ∧ p.2 ∈ A := by
  simp [tripleLabels, Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem coordinate_and_remaining_mem
    {A : Finset ℕ} {p : OrderedTriple} (hP : tripleLabels p ⊆ A) (i : Fin 3) :
    coordinate p i ∈ A ∧ (remainingPair p i).1 ∈ A ∧
      (remainingPair p i).2 ∈ A := by
  rcases tripleLabels_subset_iff.mp hP with ⟨ha, hb, hc⟩
  fin_cases i <;> simp [coordinate, remainingPair, ha, hb, hc]

theorem tripleLabels_card_three_iff (p : OrderedTriple) :
    (tripleLabels p).card = 3 ↔
      p.1.1 ≠ p.1.2 ∧ p.1.1 ≠ p.2 ∧ p.1.2 ≠ p.2 :=
  Finset.card_triple_eq_three_iff

theorem tripleLabels_card_ne_three_iff (p : OrderedTriple) :
    (tripleLabels p).card ≠ 3 ↔
      p.1.1 = p.1.2 ∨ p.1.1 = p.2 ∨ p.1.2 = p.2 := by
  change (¬ (tripleLabels p).card = 3) ↔ _
  rw [tripleLabels_card_three_iff]
  tauto

theorem mem_sixFiber_iff_triples {A : Finset ℕ} {s : ℤ} {p : Six} :
    p ∈ sixFiber A s ↔
      tripleLabels (positiveTriple p) ⊆ A ∧
      tripleLabels (negativeTriple p) ⊆ A ∧
      tripleValue (positiveTriple p) - tripleValue (negativeTriple p) = s := by
  rw [mem_sixFiber, tripleLabels_subset_iff, tripleLabels_subset_iff]
  dsimp only [positiveTriple, negativeTriple, tripleValue]
  constructor
  · rintro ⟨hc, hf, ha, hb, hd, he, hs⟩
    exact ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩, by omega⟩
  · rintro ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩, hs⟩
    exact ⟨hc, hf, ha, hb, hd, he, by omega⟩

theorem card_biUnion_image_le
    {ι α β : Type*} [DecidableEq β]
    (I : Finset ι) (S : Finset α) (f : ι → α → β) :
    (I.biUnion (fun i => S.image (f i))).card ≤ I.card * S.card := by
  calc
    _ ≤ ∑ i ∈ I, (S.image (f i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, S.card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

end W34SixCoordinates
