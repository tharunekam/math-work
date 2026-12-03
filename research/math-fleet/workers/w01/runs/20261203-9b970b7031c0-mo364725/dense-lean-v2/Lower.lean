import Stopping

namespace W01MO364725.DenseTwice

open OMA.S_mo_364725 W01MO364725.Dense W01MO364725.GeneralExpansion

/-- All one-vertex enlargements of a face. -/
def enlargements {m : ℕ} (s : Finset (Fin m)) : Finset (Finset (Fin m)) :=
  sᶜ.image (fun v => insert v s)

theorem card_enlargements {m : ℕ} (s : Finset (Fin m)) :
    (enlargements s).card = m - s.card := by
  classical
  unfold enlargements
  rw [Finset.card_image_of_injOn, Finset.card_compl, Fintype.card_fin]
  intro x hx y _ heq
  change insert x s = insert y s at heq
  have hmem : x ∈ insert y s := heq ▸ Finset.mem_insert_self x s
  exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_compl.mp hx)

/-- Two different lower faces have at most one common one-vertex enlargement. -/
theorem at_most_one_overlap {m : ℕ} {a b : Finset (Fin m)} (hc : a.card = b.card)
    (hne : a ≠ b) : (enlargements a ∩ enlargements b).card ≤ 1 := by
  classical
  obtain ⟨x, hxa, hxb⟩ := Finset.not_subset.mp (show ¬ a ⊆ b from
    fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge))
  have hsub : enlargements a ∩ enlargements b ⊆ {insert x b} := by
    intro t ht
    obtain ⟨ha, hb⟩ := Finset.mem_inter.mp ht
    obtain ⟨v, _, hav⟩ := Finset.mem_image.mp ha
    obtain ⟨w, _, hbw⟩ := Finset.mem_image.mp hb
    have hxt : x ∈ t := hav ▸ Finset.mem_insert_of_mem hxa
    have hxw : x = w := (Finset.mem_insert.mp (hbw ▸ hxt : x ∈ insert w b)).resolve_right hxb
    exact Finset.mem_singleton.mpr (by rw [hxw, hbw])
  simpa using Finset.card_le_card hsub

/-- At most one face of the next lower rank can be missing under the 2(m−n) bound. -/
theorem unique_missing_lower {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hnm : n ≤ m) (hX : IsComplex X)
    (hbound : (missing X n).card ≤ 2 * (m - n))
    {a b : Finset (Fin m)} (hac : a.card = n - 1) (hbc : b.card = n - 1)
    (ha : a ∉ X) (hb : b ∉ X) : a = b := by
  classical
  by_contra hne
  have hstar (s : Finset (Fin m)) (hs : s.card = n - 1) (hx : s ∉ X) :
      enlargements s ⊆ missing X n := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    have hvn := Finset.mem_compl.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvn, hs]; omega
    · intro hy
      exact hx (hX.2 _ hy _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  have hun := Finset.card_le_card (Finset.union_subset (hstar a hac ha) (hstar b hbc hb))
  have hint := at_most_one_overlap (hac.trans hbc.symm) hne
  have hcount := Finset.card_union_add_card_inter (enlargements a) (enlargements b)
  rw [card_enlargements, card_enlargements, hac, hbc] at hcount
  omega

/-- An extension maximal among acyclic n-complexes in the sparse range already
contains the entire next lower skeleton. -/
theorem lower_face_of_maximal {m n : ℕ} {Y : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (hbound : (missing Y n).card ≤ 2 * (m - n))
    (hmax : ∀ Z : Finset (Finset (Fin m)), Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Finset (Fin m)) (he : e.card = n - 1) : e ∈ Y := by
  classical
  by_contra hx
  obtain ⟨t, _, htc⟩ := hd.1
  have hnm : n + 1 ≤ m := by simpa [htc] using Finset.card_le_univ t
  have hout : 0 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu'⟩ := Finset.card_pos.mp hout
  have hu := Finset.mem_compl.mp hu'
  have hold (v : Fin m) (hv : v ∈ e) : (insert u e).erase v ∈ Y := by
    by_contra hmiss
    have hcard : ((insert u e).erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hv), Finset.card_insert_of_notMem hu, he]
      omega
    have eq := unique_missing_lower (by omega) (by omega) hY hbound hcard he hmiss hx
    have huv : u ≠ v := fun h => hu (h ▸ hv)
    exact hu (eq ▸ (Finset.mem_erase.mpr ⟨huv, Finset.mem_insert_self u e⟩))
  obtain ⟨hs, _, _, hc, hdim, hac, _⟩ :=
    expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) hx hu (by omega) hold
  exact hmax _ hs hc hdim hac

end W01MO364725.DenseTwice
