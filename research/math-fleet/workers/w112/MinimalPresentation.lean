import RelativeChains

/-! A minimal uniform vertex cover of size equal to the codimension is
obtained from a single central face by one private replacement per member. -/
namespace W112.MinimalPresentation

open OMA.S_mo_364725 W112.RelativeChains

variable {m n : ℕ}

/-- Each ridge has a private vertex. At the cardinality threshold the remaining
vertices form an n-face, and each ridge omits exactly one of its vertices. -/
theorem central_presentation {R : Family m} (nonempty : R.Nonempty)
    (uniform : ∀ r ∈ R, r.card = n) (budget : R.card = m - n)
    (covers : ∀ v : Fin m, ∃ r ∈ R, v ∈ r)
    (privateVertex : ∀ r ∈ R, ∃ v ∈ r, ∀ s ∈ R, v ∈ s → s = r) :
    ∃ (Y : Face m) (x y : ↥R → Fin m), Function.Injective x ∧
      (∀ i, x i ∉ Y) ∧ (∀ i, y i ∈ Y) ∧
      (∀ i : ↥R, i.1 = insert (x i) (Y.erase (y i))) ∧
      (∀ i, ∃ j, y j ≠ y i) ∧ Y.card = n ∧
      (∀ v ∉ Y, ∃ i, x i = v) := by
  classical
  choose x xin onlyOwner using fun i : ↥R => privateVertex i.1 i.2
  have injective : Function.Injective x := by
    intro i j h
    apply Subtype.ext
    exact (onlyOwner i j.1 j.2 (by rw [h]; exact xin j)).symm
  let exterior : Face m := Finset.univ.image x
  let Y : Face m := Finset.univ \ exterior
  have exteriorCard : exterior.card = R.card := by
    simp only [exterior, Finset.card_image_of_injective _ injective,
      Finset.card_univ, Fintype.card_coe]
  have yCard : Y.card = n := by
    have pos := Finset.card_pos.mpr nonempty
    have size : Y.card = m - exterior.card := by
      calc
        Y.card = (Finset.univ : Face m).card - exterior.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ _)
        _ = m - exterior.card := by rw [Finset.card_univ, Fintype.card_fin]
    omega
  have isExterior (i : ↥R) : x i ∈ exterior :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have off (i : ↥R) : x i ∉ Y := fun hv => (Finset.mem_sdiff.mp hv).2 (isExterior i)
  have internal (i : ↥R) : i.1.erase (x i) ⊆ Y := by
    intro v hv
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro he
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp he
    subst v
    have ji : j = i := Subtype.ext (onlyOwner j i.1 i.2 (Finset.mem_erase.mp hv).2).symm
    subst j
    exact (Finset.mem_erase.mp hv).1 rfl
  have uniqueMissing (i : ↥R) : ∃ v, Y \ i.1.erase (x i) = {v} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset (internal i), yCard,
      Finset.card_erase_of_mem (xin i), uniform i.1 i.2]
    have pos := Finset.card_pos.mpr (show i.1.Nonempty from ⟨x i, xin i⟩)
    have eq := uniform i.1 i.2
    omega
  choose y omitted using uniqueMissing
  have omission (i : ↥R) : y i ∈ Y ∧ y i ∉ i.1.erase (x i) := by
    apply Finset.mem_sdiff.mp
    rw [omitted i]
    exact Finset.mem_singleton_self _
  have absent (i : ↥R) : y i ∉ i.1 := by
    intro hy
    exact (omission i).2 (Finset.mem_erase.mpr
      ⟨fun eq => off i (eq ▸ (omission i).1), hy⟩)
  have shape (i : ↥R) : i.1 = insert (x i) (Y.erase (y i)) := by
    ext v
    constructor
    · intro hv
      by_cases h : v = x i
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => absent i (e ▸ hv), internal i (Finset.mem_erase.mpr ⟨h,hv⟩)⟩)
    · intro hv
      rcases Finset.mem_insert.mp hv with eq | h
      · exact eq.symm ▸ xin i
      · by_contra missing
        have he : v ∈ Y \ i.1.erase (x i) := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_erase.mp h).2, fun hv' => missing (Finset.mem_erase.mp hv').2⟩
        rw [omitted i] at he
        exact (Finset.mem_erase.mp h).1 (Finset.mem_singleton.mp he)
  refine ⟨Y, x, y, injective, off, fun i => (omission i).1, shape, ?_, yCard, ?_⟩
  · intro i
    obtain ⟨s, hs, mem⟩ := covers (y i)
    let j : ↥R := ⟨s, hs⟩
    exact ⟨j, fun eq => absent j (eq.symm ▸ mem)⟩
  · intro v hv
    have he : v ∈ exterior := by
      by_contra hn
      exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩)
    obtain ⟨i, _, eq⟩ := Finset.mem_image.mp he
    exact ⟨i, eq⟩

end W112.MinimalPresentation
