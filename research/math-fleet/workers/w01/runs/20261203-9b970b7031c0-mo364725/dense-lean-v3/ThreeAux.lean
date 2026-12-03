import Lower

namespace W01MO364725.DenseThreeAux

open OMA.S_mo_364725 OMA.R_mo_364725_R1 W01MO364725.Dense
open W01MO364725.DenseTwice W01MO364725.GeneralExpansion

/-- Integral acyclicity and lower-rank completeness leave at least one present
coface at each face of that lower rank. -/
theorem no_missing_star {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (ha : Acyclic X)
    (hl : ∀ s : Finset (Fin m), s.card = n - 1 → s ∈ X)
    {r : Finset (Fin m)} (hr : r.card = n - 1) (hroom : n ≤ m) :
    ∃ v : Fin m, v ∉ r ∧ insert v r ∈ X := by
  classical
  have hout : 0 < rᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, hr]; omega
  obtain ⟨u, hu'⟩ := Finset.card_pos.mp hout
  have hu := Finset.mem_compl.mp hu'
  let f := insert u r
  let b : Finset (Fin m) → ℤ := fun s => if f = s then 1 else 0
  have hfc : f.card = n := by
    dsimp [f]; rw [Finset.card_insert_of_notMem hu, hr]; omega
  have hchain : IsChain X (n - 2) (bd b) := by
    intro s hs
    have hcard := (bd_unit_support hs).2
    exact ⟨hl s (by omega), by omega⟩
  obtain ⟨d, hd, hfill⟩ := ha (n - 2) (bd b) hchain (bd_bd b)
  by_contra hno
  have hzero : bd d r = 0 := by
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    have hvr := (Finset.mem_sdiff.mp hv).2
    have hdz : d (insert v r) = 0 := by
      by_contra hne
      exact hno ⟨v, hvr, (hd _ hne).1⟩
    rw [hdz, mul_zero]
  have hcoef := hfill r
  have hsgn : sgn (insert u r) u = 0 := by
    rw [hzero] at hcoef
    simpa [b, f, bd_unit_insert r hu] using hcoef.symm
  have hsq := sgn_square (insert u r) u
  rw [hsgn] at hsq
  norm_num at hsq

/-- Three distinct missing lower faces force at least 3(m-n) missing ridges. -/
theorem three_lower_count {m n : ℕ} {Y : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hroom : n ≤ m) (hY : IsComplex Y)
    {a b c : Finset (Fin m)} (hac : a.card = n - 1) (hbc : b.card = n - 1)
    (hcc : c.card = n - 1) (ha : a ∉ Y) (hb : b ∉ Y) (hc : c ∉ Y)
    (hab : a ≠ b) (hac' : a ≠ c) (hbc' : b ≠ c) :
    3 * (m - n) ≤ (missing Y n).card := by
  classical
  have hstar (s : Finset (Fin m)) (hs : s.card = n - 1) (hx : s ∉ Y) :
      enlargements s ⊆ missing Y n := by
    intro t ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ht
    have hvn := Finset.mem_compl.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvn, hs]; omega
    · intro hy
      exact hx (hY.2 _ hy _ (Finset.card_pos.mp (by omega)) (Finset.subset_insert _ _))
  let A := enlargements a
  let B := enlargements b
  let C := enlargements c
  have hab1 : (A ∩ B).card ≤ 1 := at_most_one_overlap (hac.trans hbc.symm) hab
  have hac1 : (A ∩ C).card ≤ 1 := at_most_one_overlap (hac.trans hcc.symm) hac'
  have hbc1 : (B ∩ C).card ≤ 1 := at_most_one_overlap (hbc.trans hcc.symm) hbc'
  have hsub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro t ht
    obtain ⟨htab, htc⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_union.mp htab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, htc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, htc⟩)
  have hi := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) C
  have htotal : (A ∪ B ∪ C).card ≤ (missing Y n).card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (hstar a hac ha) (hstar b hbc hb)) (hstar c hcc hc))
  have haC : A.card = m - (n - 1) := (card_enlargements a).trans (by rw [hac])
  have hbC : B.card = m - (n - 1) := (card_enlargements b).trans (by rw [hbc])
  have hcC : C.card = m - (n - 1) := (card_enlargements c).trans (by rw [hcc])
  omega

/-- A maximal integral-acyclic extension has a complete lower rank when at most
3(m−n)−1 ridges are missing. -/
theorem lower_face_of_maximal_three {m n : ℕ} {Y : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (hbound : (missing Y n).card ≤ 3 * (m - n) - 1)
    (hmax : ∀ Z : Finset (Finset (Fin m)), Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Finset (Fin m)) (he : e.card = n - 1) : e ∈ Y := by
  classical
  by_contra hx
  obtain ⟨t, _, ht⟩ := hd.1
  have hroom : n + 1 ≤ m := by simpa [ht] using Finset.card_le_univ t
  have hout : 1 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu', v, hv', huv⟩ := Finset.one_lt_card.mp hout
  have hu := Finset.mem_compl.mp hu'
  have hv := Finset.mem_compl.mp hv'
  have hbad (w : Fin m) (hw : w ∉ e) :
      ∃ s : Finset (Fin m), s.card = n - 1 ∧ s ∉ Y ∧ w ∈ s ∧ s ⊆ insert w e := by
    by_contra hnone
    have hfacets (x : Fin m) (hxe : x ∈ e) : (insert w e).erase x ∈ Y := by
      by_contra hmiss
      have hcard : ((insert w e).erase x).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxe),
          Finset.card_insert_of_notMem hw, he]
        omega
      exact hnone ⟨_, hcard, hmiss, Finset.mem_erase.mpr
        ⟨fun h => hw (h ▸ hxe), Finset.mem_insert_self _ _⟩, Finset.erase_subset _ _⟩
    obtain ⟨hss, _, _, hcomplex, hdim, hacyclic, _⟩ :=
      expand_free_pair hY hd ha (Finset.card_pos.mp (by omega)) hx hw (by omega) hfacets
    exact hmax _ hss hcomplex hdim hacyclic
  obtain ⟨a, hac, ham, hua, _⟩ := hbad u hu
  obtain ⟨b, hbc, hbm, hvb, hbs⟩ := hbad v hv
  have hneA : e ≠ a := fun h => hu (h ▸ hua)
  have hneB : e ≠ b := fun h => hv (h ▸ hvb)
  have hab : a ≠ b := by
    intro h
    exact (Finset.mem_insert.mp (hbs (h ▸ hua))).elim huv hu
  have hcount := three_lower_count hn (by omega) hY he hac hbc hx ham hbm hneA hneB hab
  omega

end W01MO364725.DenseThreeAux
