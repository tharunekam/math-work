import W390PackingBridge
import W390FourTrace
import W390CubicSauer

/-! Sharp packing witnesses from the obstruction on four columns. -/

namespace W390FaceLaw

/-- Every sampled link in a clean set has no shattered set of four columns. -/
theorem clean_samples_unshattered_four {V U : Type*}
    [Fintype V] [DecidableEq V] [DecidableEq U]
    (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (C : Finset V) (hC : W390Clone.CleanOn G C)
    (f : U → V) (hf : ∀ i, f i ∈ C) (v : U)
    (S : Finset U) (hs : 4 ≤ S.card) :
    ¬ W390LinkVC.Shattered
      (W390LinkVC.link (fun i j k => bit G (f i) (f j) (f k)) v) S := by
  apply W390FourTrace.clean_unshattered_four
    (law_of_clean_samples G hG C hC f hf) v _ hs
  intro i j
  simp only [W390LinkVC.link, bit_swap G (f v) (f i) (f j)]

end W390FaceLaw

namespace W390Packing

/-- Exceeding the exact cubic Sauer threshold forces a forbidden host four-set
inside the sampled vertices. Repeated host vertices are allowed. -/
theorem bad_four_of_separating_slots_four
    {U : Type*} [Fintype U] [DecidableEq U] {m n q : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : U → Fin n) (p : U) (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : Function.Injective (fun i =>
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i)))))
    (hsauer : (∑ j ∈ Finset.range 4, q.choose j) < m) :
    ∃ S ∈ W390Clone.violations G, S ⊆ Finset.univ.image f := by
  classical
  let A := W390LinkVC.link (fun i j k => W390FaceLaw.bit G (f i) (f j) (f k)) p
  have heq (i : Fin m) : (Finset.univ : Finset (Fin q)).filter
      (fun j => A (r i) (c j) = true) =
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i))) := by
    ext j
    simp [A, pivotRows, trace, W390LinkVC.link]
  have hinj' : Function.Injective (fun i =>
      (Finset.univ : Finset (Fin q)).filter (fun j => A (r i) (c j) = true)) := by
    intro i j hij
    exact hinj ((heq i).symm.trans (hij.trans (heq j)))
  obtain ⟨S, hS, hsh⟩ := shattered_slots A r c hinj' hsauer
  by_contra hnone
  have hclean : W390Clone.CleanOn G (Finset.univ.image f) := by
    intro T hT hcard
    have hnot : T ∉ W390Clone.violations G := fun h => hnone ⟨T, h, hT⟩
    rw [W390Clone.mem_violations] at hnot
    exact ⟨fun h => hnot ⟨hcard, Or.inl h⟩, fun h => hnot ⟨hcard, Or.inr h⟩⟩
  exact W390FaceLaw.clean_samples_unshattered_four G hG _ hclean f
    (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) p S hS.ge hsh

/-- A clean sample admits at most the first four binomial coefficients in
pairwise distinct pivot-link traces. -/
theorem clean_separating_slots_bound_four
    {U : Type*} [Fintype U] [DecidableEq U] {m n q : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : U → Fin n) (p : U) (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : Function.Injective (fun i =>
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i)))))
    (hclean : W390Clone.CleanOn G (Finset.univ.image f)) :
    m ≤ ∑ j ∈ Finset.range 4, q.choose j := by
  classical
  by_contra! hsauer
  obtain ⟨S, hS, hsub⟩ := bad_four_of_separating_slots_four G hG f p r c hinj hsauer
  obtain ⟨hcard, hbad⟩ := (W390Clone.mem_violations G S).mp hS
  have hc := hclean S hsub hcard
  rcases hbad with hOne | hFour
  · exact hc.1 hOne
  · exact hc.2 hFour

/-- The explicit number of rows needed by the sharp packing construction.
For at least two columns, this row count is bounded by the cube. -/
theorem bad_four_of_cubic_separating_slots
    {U : Type*} [Fintype U] [DecidableEq U] {n q : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : U → Fin n) (p : U) (r : Fin (W390CubicSauer.rowCount q) → U) (c : Fin q ↪ U)
    (hinj : Function.Injective (fun i =>
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i))))) :
    ∃ S ∈ W390Clone.violations G, S ⊆ Finset.univ.image f := by
  exact bad_four_of_separating_slots_four G hG f p r c hinj
    (W390CubicSauer.sum_lt_rowCount q)

end W390Packing
