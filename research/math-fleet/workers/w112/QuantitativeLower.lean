import TwoMissingRidges

namespace W112.Quantitative

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.LocalCompletion

/-- Top simplices with at least three missing ridges in the specified family. -/
def badCofaces {m : ℕ} (X : Family m) (n : ℕ) : Family m :=
  Finset.univ.filter fun T => T.card = n + 1 ∧ 3 ≤ (absent X n T).card

/-- At a missing codimension-two face of a maximal extension, every one-vertex
enlargement has only bad top cofaces. -/
theorem all_enlargements_bad {m n : ℕ} {Y : Family m} (hn : 2 ≤ n)
    (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    {e : Face m} (he : e.card = n - 1) (hm : e ∉ Y) {u : Fin m} (hu : u ∉ e) :
    ((insert u e)ᶜ.image (fun v => insert v (insert u e))) ⊆ badCofaces Y n := by
  classical
  let f := insert u e
  have ef : e ⊆ f := Finset.subset_insert _ _
  have ep : e.Nonempty := Finset.card_pos.mp (by omega)
  have fc : f.card = n := by
    dsimp [f]
    rw [Finset.card_insert_of_notMem hu, he]
    omega
  obtain ⟨x, hxe, hxmiss⟩ : ∃ x ∈ e, f.erase x ∉ Y := by
    by_contra! hfacets
    obtain ⟨larger, _, _, cz, dz, az, _⟩ :=
      expand_free_pair hY hd ha ep hm hu (by omega) hfacets
    exact maximal _ larger cz dz az
  have hxf : x ∈ f := ef hxe
  have hux : u ≠ x := fun eq => hu (eq ▸ hxe)
  have erased_nonempty : (f.erase x).Nonempty :=
    ⟨u, Finset.mem_erase.mpr ⟨hux, Finset.mem_insert_self _ _⟩⟩
  intro T hT
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
  have hvf : v ∉ f := Finset.mem_compl.mp hv
  have hve : v ∉ e := fun hv' => hvf (ef hv')
  have hvx : v ≠ x := fun eq => hvf (eq ▸ hxf)
  have hvr : v ∉ f.erase x := fun hv' => hvf (Finset.mem_of_mem_erase hv')
  let g := insert v e
  let h := insert v (f.erase x)
  have fT : f ⊆ insert v f := Finset.subset_insert _ _
  have gT : g ⊆ insert v f := Finset.insert_subset (Finset.mem_insert_self _ _) (ef.trans fT)
  have hT : h ⊆ insert v f :=
    Finset.insert_subset (Finset.mem_insert_self _ _) ((Finset.erase_subset _ _).trans fT)
  have Mf : f ∈ absent Y n (insert v f) :=
    mem_absent.mpr ⟨fc, fun hf => hm (hY.2 _ hf _ ep ef), fT⟩
  have Mg : g ∈ absent Y n (insert v f) := by
    refine mem_absent.mpr ⟨?_, fun hg => hm (hY.2 _ hg _ ep (Finset.subset_insert _ _)), gT⟩
    dsimp [g]
    rw [Finset.card_insert_of_notMem hve, he]
    omega
  have Mh : h ∈ absent Y n (insert v f) := by
    refine mem_absent.mpr ⟨?_, fun hh => hxmiss (hY.2 _ hh _ erased_nonempty
      (Finset.subset_insert _ _)), hT⟩
    dsimp [h]
    rw [Finset.card_insert_of_notMem hvr, Finset.card_erase_of_mem hxf, fc]
    omega
  have fg : f ≠ g := fun eq => hvf (eq.symm ▸ (Finset.mem_insert_self v e))
  have fh : f ≠ h := fun eq => hvf (eq.symm ▸ (Finset.mem_insert_self v (f.erase x)))
  have gh : g ≠ h := by
    intro eq
    have hxg : x ∈ g := Finset.mem_insert_of_mem hxe
    have hxh : x ∈ h := eq ▸ hxg
    exact (Finset.mem_insert.mp hxh).elim hvx.symm (Finset.notMem_erase _ _)
  have sub : ({f, g, h} : Family m) ⊆ absent Y n (insert v f) := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact Mf
    · exact Mg
    · exact Mh
  have card_three : ({f, g, h} : Family m).card = 3 := by simp [fg, fh, gh]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · change (insert v f).card = n + 1
    rw [Finset.card_insert_of_notMem hvf, fc]
  · rw [← card_three]
    exact Finset.card_le_card sub

theorem lower_complete_of_few_bad {m n : ℕ} {Y : Family m} (hn : 2 ≤ n)
    (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (few : (badCofaces Y n).card < m - n)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Face m) (he : e.card = n - 1) : e ∈ Y := by
  classical
  by_contra hm
  obtain ⟨t, _, ht⟩ := hd.1
  have room : n + 1 ≤ m := by simpa [ht] using Finset.card_le_univ t
  have outside : 0 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu'⟩ := Finset.card_pos.mp outside
  have hu := Finset.mem_compl.mp hu'
  have bound := Finset.card_le_card (all_enlargements_bad hn hY hd ha maximal he hm hu)
  rw [card_enlargements, Finset.card_insert_of_notMem hu, he] at bound
  omega

end W112.Quantitative
