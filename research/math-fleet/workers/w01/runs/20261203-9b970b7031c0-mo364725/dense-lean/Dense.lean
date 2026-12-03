import GeneralExpansion

namespace W01MO364725.Dense

open OMA.S_mo_364725 W01MO364725.GeneralExpansion

/-- The missing faces on exactly n vertices. -/
def missing {m : ℕ} (X : Finset (Finset (Fin m))) (n : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun t => t.card = n ∧ t ∉ X)

/-- If there are at most as many missing faces as outside vertices, a specified missing
face admits a coface whose other facets are present. -/
theorem exists_free_coface {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} (he : e.card = n) (hx : e ∉ X)
    (hbound : (missing X n).card ≤ m - n) :
    ∃ u : Fin m, u ∉ e ∧ ∀ t : Finset (Fin m),
      t ⊆ insert u e → t.card = n → t ≠ e → t ∈ X := by
  classical
  by_contra h
  push Not at h
  have hw (v : Fin m) : ∃ t : Finset (Fin m), v ∉ e →
      t ⊆ insert v e ∧ t.card = n ∧ t ≠ e ∧ t ∉ X := by
    by_cases hv : v ∈ e
    · exact ⟨e, fun hnv => (hnv hv).elim⟩
    · obtain ⟨t, ht, hcard, hne, hmiss⟩ := h v hv
      exact ⟨t, fun _ => ⟨ht, hcard, hne, hmiss⟩⟩
  choose f hf using hw
  have hcontains (v : Fin m) (hv : v ∉ e) : v ∈ f v := by
    obtain ⟨hs, hc, hne, _⟩ := hf v hv
    by_contra hnv
    apply hne
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    intro w hw
    exact (Finset.mem_insert.mp (hs hw)).resolve_left (fun heq => hnv (heq ▸ hw))
  have hmap : Set.MapsTo f (eᶜ : Finset (Fin m)) ((missing X n).erase e) := by
    intro v hv
    obtain ⟨_, hc, hne, hmiss⟩ := hf v (Finset.mem_compl.mp hv)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hmiss⟩⟩
  have hinj : Set.InjOn f (eᶜ : Finset (Fin m)) := by
    intro v hv w hw heq
    have hnv := Finset.mem_compl.mp hv
    have hnw := Finset.mem_compl.mp hw
    have hvw : v ∈ f w := heq ▸ hcontains v hnv
    exact (Finset.mem_insert.mp ((hf w hnw).1 hvw)).resolve_right hnv
  have hcount := Finset.card_le_card_of_injOn f hmap hinj
  have hem : e ∈ missing X n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hx⟩
  have hpos : 0 < (missing X n).card := Finset.card_pos.mpr ⟨e, hem⟩
  rw [Finset.card_compl, Fintype.card_fin, he, Finset.card_erase_of_mem hem] at hcount
  omega

/-- An integral-acyclic complex missing at most m−n ridges admits a same-dimensional
integral-acyclic extension with complete ridge skeleton. -/
theorem complete_of_few_missing {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 2 ≤ n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (hbound : (missing X n).card ≤ m - n) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  classical
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hinit : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hinit⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hx
  have hmiss : missing Y n ⊆ missing X n := by
    intro t ht
    obtain ⟨hu, hc, hy⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hu, hc, fun hx => hy (hXY hx)⟩
  obtain ⟨u, hu, hother⟩ := exists_free_coface he hx ((Finset.card_le_card hmiss).trans hbound)
  let Z := insert (insert u e) (insert e Y)
  obtain ⟨hlt, hZ, hzd, hza, _, _⟩ := expand_missing_ridge hY hyd hya hn he hx hu hother
  have hz : Z ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hXY.trans (Finset.ssubset_iff_subset_ne.mp hlt).1, hZ, hzd, hza⟩
  exact (not_le_of_gt (Finset.card_lt_card hlt)) (hmax Z hz)

/-- The original extension conclusion for every positive dimension when the number
of missing ridges is at most the number of vertices outside a ridge. -/
theorem dense_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 0 < n) (hX : IsComplex X) (hd : HasDim X n)
    (hv : ∀ v : Fin m, {v} ∈ X) (ha : Acyclic X)
    (hbound : (missing X n).card ≤ m - n) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  by_cases hdim : n = 1
  · subst n
    refine ⟨X, Finset.Subset.rfl, hX, hd, ha, ?_⟩
    intro s hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    exact hv v
  · exact complete_of_few_missing (by omega) hX hd ha hbound

end W01MO364725.Dense
