import CompletionBasis

/-!
# Choosing actual top simplices in the registered extension problem

The only choice is a family of new top simplices. All lower faces are included
and every old face is retained. The equivalence uses the signed boundary of the
registered integral chain complex on the same vertex set.
-/

namespace W112.SelectFacets

open OMA.S_mo_364725 W112.RelativeChains W112.CompletionBasis

variable {m p n : ℕ}

def selectedComplex (X J : Family m) (n : ℕ) : Family m :=
  (X ∪ J) ∪ Finset.univ.filter (fun s : Face m => s.Nonempty ∧ s.card ≤ n)

@[simp] theorem mem_selectedComplex {X J : Family m} {s : Face m} :
    s ∈ selectedComplex X J n ↔ s ∈ X ∨ s ∈ J ∨ (s.Nonempty ∧ s.card ≤ n) := by
  simp [selectedComplex, or_assoc]

def BasisOnNew (X J : Family m) (p : ℕ) : Prop :=
  ∀ z : Face m → ℤ, Grade (p+1) z → (∀ s, bd z s = 0) →
    ∃! u : Face m → ℤ, IsChain J (p+1) u ∧ ∀ s, s ∉ X → bd u s = z s

private theorem construction {X J : Family m} (hX : IsComplex X)
    (hd : HasDim X n) (hj : ∀ s ∈ J, s.card = n+1 ∧ s ∉ X) :
    X ⊆ selectedComplex X J n ∧ IsComplex (selectedComplex X J n) ∧
    HasDim (selectedComplex X J n) n ∧ FullLower (selectedComplex X J n) n := by
  classical
  have grow : X ⊆ selectedComplex X J n :=
    fun _ hs => mem_selectedComplex.mpr (Or.inl hs)
  have full : FullLower (selectedComplex X J n) n :=
    fun _ hs hc => mem_selectedComplex.mpr (Or.inr (Or.inr ⟨hs, hc⟩))
  refine ⟨grow, ⟨?_, ?_⟩, ⟨?_, ?_⟩, full⟩
  · intro s hs
    rcases mem_selectedComplex.mp hs with hx | hnew | hsmall
    · exact hX.1 _ hx
    · have hg := (hj _ hnew).1
      exact Finset.card_pos.mp (by omega)
    · exact hsmall.1
  · intro s hs t ht hts
    rcases mem_selectedComplex.mp hs with hx | hnew | hsmall
    · exact grow (hX.2 _ hx _ ht hts)
    · by_cases heq : t = s
      · exact heq ▸ mem_selectedComplex.mpr (Or.inr (Or.inl hnew))
      · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, heq⟩)
        have hg := (hj _ hnew).1
        exact full _ ht (by omega)
    · exact full _ ht ((Finset.card_le_card hts).trans hsmall.2)
  · obtain ⟨s, hs, hc⟩ := hd.1
    exact ⟨s, grow hs, hc⟩
  · intro s hs
    rcases mem_selectedComplex.mp hs with hx | hnew | hsmall
    · exact hd.2 _ hx
    · exact (hj _ hnew).1.le
    · exact hsmall.2.trans (Nat.le_succ n)

private theorem selected_chain {X J : Family m}
    (hj : ∀ s ∈ J, s.card = n+1 ∧ s ∉ X) (u : Face m → ℤ) :
    IsChain (selectedComplex X J n \ X) n u ↔ IsChain J n u := by
  constructor
  · intro h s hs
    obtain ⟨hm, hg⟩ := h s hs
    obtain ⟨hy, hx⟩ := Finset.mem_sdiff.mp hm
    rcases mem_selectedComplex.mp hy with h | h | h
    · exact (hx h).elim
    · exact ⟨h, hg⟩
    · have hc := h.2
      omega
  · intro h s hs
    obtain ⟨hm, hg⟩ := h s hs
    exact ⟨Finset.mem_sdiff.mpr ⟨mem_selectedComplex.mpr (Or.inr (Or.inl hm)), (hj _ hm).2⟩, hg⟩

/-- The entire registered conclusion for positive dimension is equivalent to
choosing new, actual top simplices whose projected boundaries give a basis. -/
theorem extension_iff_selected_columns {X : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (acX : Acyclic X) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = p+1 → s ∈ Y) ↔
    ∃ J : Family m, (∀ s ∈ J, s.card = p+2 ∧ s ∉ X) ∧ BasisOnNew X J p := by
  classical
  constructor
  · rintro ⟨Y, sub, hY, dimY, acY, skel⟩
    let J : Family m := (Y \ X).filter (fun s => s.card = p+2)
    have hj (s : Face m) (hs : s ∈ J) : s.card = p+2 ∧ s ∉ X := by
      obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hs
      exact ⟨hc, (Finset.mem_sdiff.mp hm).2⟩
    have full : FullLower Y (p+1) := by
      intro s hs hsize
      obtain ⟨q, _, hq⟩ := dimY.1
      have hroom : p+1 ≤ (Finset.univ : Face m).card := by
        have hle := Finset.card_le_card (Finset.subset_univ q)
        omega
      obtain ⟨t, hst, _, ht⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsize hroom
      exact hY.2 _ (skel _ ht) _ hs hst
    have oldNew (u : Face m → ℤ) : IsChain (Y \ X) (p+1) u ↔ IsChain J (p+1) u := by
      constructor
      · intro h s hs
        obtain ⟨hm, hc⟩ := h s hs
        exact ⟨Finset.mem_filter.mpr ⟨hm, hc⟩, hc⟩
      · intro h s hs
        obtain ⟨hm, hc⟩ := h s hs
        exact ⟨(Finset.mem_filter.mp hm).1, hc⟩
    have basis := projectedBasis_of_acyclic sub hX acX hY dimY full acY
    refine ⟨J, hj, ?_⟩
    intro z gz cz
    simpa only [oldNew] using basis z gz cz
  · rintro ⟨J, hj, basis⟩
    let Y := selectedComplex X J (p+1)
    obtain ⟨sub, hY, dimY, full⟩ := construction hX dimX hj
    have py : ProjectedBasis X Y p := by
      intro z gz cz
      change ∃! u : Face m → ℤ, IsChain (selectedComplex X J (p+1) \ X) (p+1) u ∧
        ∀ s, s ∉ X → bd u s = z s
      simpa only [selected_chain hj] using basis z gz cz
    refine ⟨Y, sub, hY, dimY, acyclic_of_projectedBasis sub hX acX hY dimY full py, ?_⟩
    intro s hs
    exact full s (Finset.card_pos.mp (by omega)) hs.le

end W112.SelectFacets
