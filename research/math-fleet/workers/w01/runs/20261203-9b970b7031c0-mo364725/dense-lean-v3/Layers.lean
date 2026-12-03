import Stopping

namespace W01MO364725.ThreeLayers

open W01MO364725.Stopping

/-- Missing faces with one specified outside vertex, recorded by their traces on T. -/
def children {m : ℕ} (M : Finset (Finset (Fin m))) (n : ℕ)
    (T : Finset (Fin m)) (w : Fin m) : Finset (Finset (Fin m)) :=
  (T.powersetCard (n - 1)).filter (fun r => insert w r ∈ M)

/-- Outside vertex pairs realized by a missing face. -/
def outsidePairs {m : ℕ} (M : Finset (Finset (Fin m))) (T : Finset (Fin m)) :
    Finset (Finset (Fin m)) :=
  (M.filter (fun t => (t \ T).card = 2)).image (fun t => t \ T)

/-- Counting inside faces, single-outside-vertex faces, and the realized pairs
of outside vertices never counts a missing face more than once. -/
theorem layer_tally {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (_hn : 2 ≤ n) (_hT : T.card = n + 1) (_hcard : ∀ t ∈ M, t.card = n) :
    (M.filter (· ⊆ T)).card + (∑ w ∈ Tᶜ, (children M n T w).card) +
      (outsidePairs M T).card ≤ M.card := by
  classical
  let A := M.filter (· ⊆ T)
  let V (w : Fin m) := M.filter (fun t => t \ T = {w})
  let B := Tᶜ.biUnion V
  let C := M.filter (fun t => (t \ T).card = 2)
  have hsingle (w : Fin m) (hw : w ∉ T) : (children M n T w).card ≤ (V w).card := by
    apply Finset.card_le_card_of_injOn (fun r => insert w r)
    · intro r hr
      obtain ⟨hr', hrm⟩ := Finset.mem_filter.mp hr
      have hrt := (Finset.mem_powersetCard.mp hr').1
      exact Finset.mem_filter.mpr ⟨hrm, by
        rw [Finset.insert_sdiff_of_notMem _ hw, Finset.sdiff_eq_empty_iff_subset.mpr hrt]
        rfl⟩
    · intro r hr s hs heq
      have hrt := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hr).1).1
      have hst := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1
      have hwr : w ∉ r := fun h => hw (hrt h)
      have hws : w ∉ s := fun h => hw (hst h)
      have h := congrArg (fun t : Finset (Fin m) => t.erase w) heq
      simpa only [Finset.erase_insert hwr, Finset.erase_insert hws] using h
  have hvpair : (↑(Tᶜ) : Set (Fin m)).PairwiseDisjoint V := by
    intro v _ w _ hvw
    apply Finset.disjoint_left.mpr
    intro t ht₁ ht₂
    have eq : ({v} : Finset (Fin m)) = {w} :=
      (Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2
    exact hvw (Finset.singleton_inj.mp eq)
  have hsum := Finset.sum_le_sum (s := Tᶜ)
    (fun w hw => hsingle w (Finset.mem_compl.mp hw))
  rw [← Finset.card_biUnion hvpair] at hsum
  change _ ≤ B.card at hsum
  have hB (t : Finset (Fin m)) (ht : t ∈ B) : t ∈ M ∧ (t \ T).card = 1 := by
    obtain ⟨w, _, h⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp h
    exact ⟨hm, by rw [hs, Finset.card_singleton]⟩
  have hA (t : Finset (Fin m)) (ht : t ∈ A) : t ∈ M ∧ (t \ T).card = 0 := by
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp ht
    exact ⟨hm, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty]⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.mpr (by
    intro t ha hb
    have := (hA t ha).2
    have := (hB t hb).2
    omega)
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr (by
    intro t ht hc
    have htwo : (t \ T).card = 2 := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_union.mp ht with h | h
    · have := (hA t h).2; omega
    · have := (hB t h).2; omega)
  have htotal : (A ∪ B ∪ C).card ≤ M.card := by
    apply Finset.card_le_card
    apply Finset.union_subset _ (Finset.filter_subset _ _)
    exact Finset.union_subset (Finset.filter_subset _ _) (fun _ ht => (hB _ ht).1)
  rw [Finset.card_union_of_disjoint hdABC, Finset.card_union_of_disjoint hdAB] at htotal
  have hpairs : (outsidePairs M T).card ≤ C.card := Finset.card_image_le
  change A.card + _ + _ ≤ M.card
  omega

/-- Distinct single-vertex layers force a face whose outside part is their pair. -/
theorem unlike_forces_pair {m n : ℕ} {M : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (_hT : T.card = n + 1) (hcard : ∀ t ∈ M, t.card = n)
    (hstop : Stops M) {v w : Fin m} (hv : v ∉ T) (hw : w ∉ T)
    (hne : children M n T v ≠ children M n T w) :
    ({v,w} : Finset (Fin m)) ∈ outsidePairs M T := by
  classical
  have directed (a b : Fin m) (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b)
      (hnsub : ¬ children M n T a ⊆ children M n T b) :
      ({a,b} : Finset (Fin m)) ∈ outsidePairs M T := by
    obtain ⟨r, hra, hrb⟩ := Finset.not_subset.mp hnsub
    obtain ⟨hrpow, hrM⟩ := Finset.mem_filter.mp hra
    obtain ⟨hrt, hrc⟩ := Finset.mem_powersetCard.mp hrpow
    have hnot : insert b r ∉ M := fun hm => hrb (Finset.mem_filter.mpr ⟨hrpow, hm⟩)
    have hbr : b ∉ r := fun h => hb (hrt h)
    have hba : b ∉ insert a r := fun h => (Finset.mem_insert.mp h).elim hab.symm hbr
    obtain ⟨s, hsM, hsne, hs⟩ := hstop (insert a r) hrM b hba
    have hsc := hcard s hsM
    have hbs : b ∈ s := by
      by_contra hno
      apply hsne
      apply Finset.eq_of_subset_of_card_le _ (by rw [hcard _ hrM, hsc])
      intro x hx
      exact (Finset.mem_insert.mp (hs hx)).resolve_left (fun h => hno (h ▸ hx))
    have has : a ∈ s := by
      by_contra hno
      apply hnot
      suffices eq : s = insert b r by exact eq ▸ hsM
      apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_insert_of_notMem hbr, hrc, hsc]; omega)
      intro x hx
      rcases Finset.mem_insert.mp (hs hx) with hxb | hxr
      · exact Finset.mem_insert.mpr (Or.inl hxb)
      · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp hxr).resolve_left (fun h => hno (h ▸ hx)))
    have hsd : s \ T = {a,b} := by
      ext x
      constructor
      · intro h
        obtain ⟨hxs, hxT⟩ := Finset.mem_sdiff.mp h
        rcases Finset.mem_insert.mp (hs hxs) with hxb | hxr
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hxb)
        · exact Finset.mem_insert.mpr (Or.inl
            ((Finset.mem_insert.mp hxr).resolve_right (fun h => hxT (hrt h))))
      · intro h
        rcases Finset.mem_insert.mp h with hxa | hxb
        · exact hxa ▸ Finset.mem_sdiff.mpr ⟨has, ha⟩
        · exact (Finset.mem_singleton.mp hxb) ▸ Finset.mem_sdiff.mpr ⟨hbs, hb⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsM, by rw [hsd, Finset.card_pair hab]⟩, hsd⟩
  have hvw : v ≠ w := fun h => hne (h ▸ rfl)
  by_cases hsub : children M n T v ⊆ children M n T w
  · have rev := directed w v hw hv hvw.symm (fun h => hne (Finset.Subset.antisymm hsub h))
    simpa only [Finset.pair_comm w v] using rev
  · exact directed v w hv hw hvw hsub

end W01MO364725.ThreeLayers
