import W390PackingDensity
import W390FaceLaw
import W390SparseRepair

namespace W390Packing

/-- Sauer–Shelah for incidence matrices, with the shattered indices embedded in the
ambient slot type and all witnessing rows taken from the given row slots. -/
theorem shattered_slots {U : Type*} [DecidableEq U] {m q k : ℕ} (A : U → U → Bool)
    (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : Function.Injective (fun i =>
      (Finset.univ : Finset (Fin q)).filter (fun j => A (r i) (c j) = true)))
    (hsauer : (∑ j ∈ Finset.range k, q.choose j) < m) :
    ∃ S : Finset U, S.card = k ∧ W390LinkVC.Shattered A S := by
  classical
  let row := fun i : Fin m => (Finset.univ : Finset (Fin q)).filter
    (fun j => A (r i) (c j) = true)
  have hcard : (Finset.univ.image row).card = m := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  obtain ⟨S, hS, hsh⟩ := exists_shattered_of_card (Finset.univ.image row) (by rwa [hcard])
  refine ⟨S.map c, by simpa only [Finset.card_map] using hS, ?_⟩
  intro T _
  let J := S.filter (fun j => c j ∈ T)
  obtain ⟨t, ht, hint⟩ := hsh (show J ⊆ S from Finset.filter_subset _ _)
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨r i, ?_⟩
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
  have hiff : A (r i) (c j) = true ↔ c j ∈ T := by
    calc
      _ ↔ j ∈ S ∩ row i := by simp [row, hj]
      _ ↔ j ∈ J := by rw [hint]
      _ ↔ _ := by simp [J, hj]
  by_cases he : c j ∈ T
  · simpa [he] using hiff.mpr he
  · have hn : A (r i) (c j) ≠ true := fun h => he (hiff.mp h)
    cases hb : A (r i) (c j) <;> simp_all

/-- Binary neighborhoods in one pivot link. -/
def pivotRows {n : ℕ} (G : Finset (Finset (Fin n))) (p a : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun b => W390LinkVC.link (W390FaceLaw.bit G) p a b = true)

/-- An ordered incidence witness in the pivot link forces a forbidden host four-set
among the sampled vertices. -/
theorem bad_four_of_separating_slots {U : Type*} [Fintype U] [DecidableEq U] {m n q : ℕ}
    (G : Finset (Finset (Fin n))) (hG : G ⊆ Finset.univ.powersetCard 3)
    (f : U → Fin n) (p : U) (r : Fin m → U) (c : Fin q ↪ U)
    (hinj : Function.Injective (fun i =>
      trace (fun j => f (c j)) (pivotRows G (f p) (f (r i)))))
    (hsauer : (∑ j ∈ Finset.range 252, q.choose j) < m) :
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
  exact W390FaceLaw.clean_samples_unshattered G hG _ hclean f
    (fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)) p S hS.ge hsh

end W390Packing
