import W34SixCoordinates

/-!
# Covers of internally repeated triples

There are three positions for an internal repetition. For each position the
opposite ordinary sum fiber has at most six elements, giving eighteen times the
square of the ambient cardinality for each sign.
-/

open scoped BigOperators

namespace W34RepeatedExceptions

open W34Signed W34Energy W34TripleOrderings W34SixCoordinates

abbrev RepeatingCandidate := Σ _ : ℕ × ℕ, OrderedTriple

def repeatedTriple (r : Fin 3) (u v : ℕ) : OrderedTriple :=
  if r = 0 then ((u, u), v) else
    if r = 1 then ((u, v), u) else ((v, u), u)

def positiveRepeatedSource (A : Finset ℕ) (s : ℤ) : Finset RepeatingCandidate :=
  (A ×ˢ A).sigma (fun q =>
    sumTripleFiber A (2 * (q.1 : ℤ) + (q.2 : ℤ) - s))

def negativeRepeatedSource (A : Finset ℕ) (s : ℤ) : Finset RepeatingCandidate :=
  (A ×ˢ A).sigma (fun q =>
    sumTripleFiber A (2 * (q.1 : ℤ) + (q.2 : ℤ) + s))

def positiveRepeatedMap (r : Fin 3) (q : RepeatingCandidate) : Six :=
  fromTriples (repeatedTriple r q.1.1 q.1.2) q.2

def negativeRepeatedMap (r : Fin 3) (q : RepeatingCandidate) : Six :=
  fromTriples q.2 (repeatedTriple r q.1.1 q.1.2)

def positiveRepeatedCover (A : Finset ℕ) (s : ℤ) : Finset Six :=
  Finset.univ.biUnion (fun r : Fin 3 =>
    (positiveRepeatedSource A s).image (positiveRepeatedMap r))

def negativeRepeatedCover (A : Finset ℕ) (s : ℤ) : Finset Six :=
  Finset.univ.biUnion (fun r : Fin 3 =>
    (negativeRepeatedSource A s).image (negativeRepeatedMap r))

theorem card_positiveRepeatedSource_le
    {A : Finset ℕ} (hB3 : IsB3 A) (s : ℤ) :
    (positiveRepeatedSource A s).card ≤ 6 * A.card ^ 2 := by
  rw [positiveRepeatedSource, Finset.card_sigma]
  calc
    _ ≤ ∑ _q ∈ A ×ˢ A, 6 :=
      Finset.sum_le_sum (fun _ _ => card_sumTripleFiber_le_six hB3 _)
    _ = _ := by simp [pow_two, Nat.mul_comm, Nat.mul_left_comm]

theorem card_negativeRepeatedSource_le
    {A : Finset ℕ} (hB3 : IsB3 A) (s : ℤ) :
    (negativeRepeatedSource A s).card ≤ 6 * A.card ^ 2 := by
  rw [negativeRepeatedSource, Finset.card_sigma]
  calc
    _ ≤ ∑ _q ∈ A ×ˢ A, 6 :=
      Finset.sum_le_sum (fun _ _ => card_sumTripleFiber_le_six hB3 _)
    _ = _ := by simp [pow_two, Nat.mul_comm, Nat.mul_left_comm]

theorem card_positiveRepeatedCover_le
    {A : Finset ℕ} (hB3 : IsB3 A) (s : ℤ) :
    (positiveRepeatedCover A s).card ≤ 18 * A.card ^ 2 := by
  calc
    _ ≤ 3 * (positiveRepeatedSource A s).card := by
      simpa only [positiveRepeatedCover, Finset.card_univ, Fintype.card_fin] using
        card_biUnion_image_le (Finset.univ : Finset (Fin 3))
          (positiveRepeatedSource A s) positiveRepeatedMap
    _ ≤ 3 * (6 * A.card ^ 2) :=
      Nat.mul_le_mul_left 3 (card_positiveRepeatedSource_le hB3 s)
    _ = _ := by ring

theorem card_negativeRepeatedCover_le
    {A : Finset ℕ} (hB3 : IsB3 A) (s : ℤ) :
    (negativeRepeatedCover A s).card ≤ 18 * A.card ^ 2 := by
  calc
    _ ≤ 3 * (negativeRepeatedSource A s).card := by
      simpa only [negativeRepeatedCover, Finset.card_univ, Fintype.card_fin] using
        card_biUnion_image_le (Finset.univ : Finset (Fin 3))
          (negativeRepeatedSource A s) negativeRepeatedMap
    _ ≤ 3 * (6 * A.card ^ 2) :=
      Nat.mul_le_mul_left 3 (card_negativeRepeatedSource_le hB3 s)
    _ = _ := by ring

theorem mem_positiveRepeatedCover
    {A : Finset ℕ} {s : ℤ} {p : Six} (hp : p ∈ sixFiber A s)
    (hrep : (positiveTriple p).1.1 = (positiveTriple p).1.2 ∨
      (positiveTriple p).1.1 = (positiveTriple p).2 ∨
      (positiveTriple p).1.2 = (positiveTriple p).2) :
    p ∈ positiveRepeatedCover A s := by
  rcases p with ⟨⟨c, f⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩
  rcases mem_sixFiber.mp hp with ⟨hc, hf, ha, hb, hd, he, hs⟩
  dsimp only [positiveTriple] at hrep
  dsimp only at hs
  rcases hrep with hab | hac | hbc
  · subst b
    let q : RepeatingCandidate := ⟨(a, c), ((d, e), f)⟩
    have hq : q ∈ positiveRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨ha, hc⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨hd, he, hf, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  · subst c
    let q : RepeatingCandidate := ⟨(a, b), ((d, e), f)⟩
    have hq : q ∈ positiveRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨hd, he, hf, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨1, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  · subst c
    let q : RepeatingCandidate := ⟨(b, a), ((d, e), f)⟩
    have hq : q ∈ positiveRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨hb, ha⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨hd, he, hf, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨2, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩

theorem mem_negativeRepeatedCover
    {A : Finset ℕ} {s : ℤ} {p : Six} (hp : p ∈ sixFiber A s)
    (hrep : (negativeTriple p).1.1 = (negativeTriple p).1.2 ∨
      (negativeTriple p).1.1 = (negativeTriple p).2 ∨
      (negativeTriple p).1.2 = (negativeTriple p).2) :
    p ∈ negativeRepeatedCover A s := by
  rcases p with ⟨⟨c, f⟩, ⟨⟨a, b⟩, ⟨d, e⟩⟩⟩
  rcases mem_sixFiber.mp hp with ⟨hc, hf, ha, hb, hd, he, hs⟩
  dsimp only [negativeTriple] at hrep
  dsimp only at hs
  rcases hrep with hde | hdf | hef
  · subst e
    let q : RepeatingCandidate := ⟨(d, f), ((a, b), c)⟩
    have hq : q ∈ negativeRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨hd, hf⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨ha, hb, hc, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  · subst f
    let q : RepeatingCandidate := ⟨(d, e), ((a, b), c)⟩
    have hq : q ∈ negativeRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨hd, he⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨ha, hb, hc, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨1, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  · subst f
    let q : RepeatingCandidate := ⟨(e, d), ((a, b), c)⟩
    have hq : q ∈ negativeRepeatedSource A s := by
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_product.mpr ⟨he, hd⟩, ?_⟩
      apply mem_sumTripleFiber.mpr
      exact ⟨ha, hb, hc, by dsimp only [q]; omega⟩
    exact Finset.mem_biUnion.mpr
      ⟨2, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩

end W34RepeatedExceptions
