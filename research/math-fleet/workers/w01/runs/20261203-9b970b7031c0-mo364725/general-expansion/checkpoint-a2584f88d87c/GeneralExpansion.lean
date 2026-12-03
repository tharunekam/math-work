import OMAReductions.R_mo_364725_R1

namespace W01MO364725.GeneralExpansion

open OMA.S_mo_364725 OMA.R_mo_364725_R1

/-- Every nonempty subface apart from the new face and its coface lies in an old facet. -/
theorem old_subface {m : ℕ} {X : Finset (Finset (Fin m))}
    {e t : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X)
    (ht : t.Nonempty) (hsub : t ⊆ insert u e) (hne : t ≠ e) (hnf : t ≠ insert u e) :
    t ∈ X := by
  classical
  by_cases h : e ⊆ t
  · by_cases hut : u ∈ t
    · exact (hnf (Finset.Subset.antisymm hsub (Finset.insert_subset hut h))).elim
    · apply (hne _).elim
      apply Finset.Subset.antisymm _ h
      intro x hxt
      exact (Finset.mem_insert.mp (hsub hxt)).resolve_left (fun hxu => hut (hxu ▸ hxt))
  · obtain ⟨v, hve, hvt⟩ := Finset.not_subset.mp h
    apply hX.2 _ (hfacets v hve) _ ht
    intro x hxt
    exact Finset.mem_erase.mpr ⟨fun hxv => hvt (hxv ▸ hxt), hsub hxt⟩

/-- An elementary expansion in any face degree. If the missing face has at least two
vertices, the set of vertices is unchanged even when the ambient complex omits vertices. -/
theorem expand_free_pair {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e) (hcard : e.card ≤ n)
    (hfacets : ∀ v ∈ e, (insert u e).erase v ∈ X) :
    let f := insert u e
    let Y := insert f (insert e X)
    X ⊂ Y ∧ e ∈ Y ∧ Y.card = X.card + 2 ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (2 ≤ e.card → ∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) := by
  classical
  let f := insert u e
  let Y := insert f (insert e X)
  have hfc : f.card = e.card + 1 := Finset.card_insert_of_notMem hu
  have hef : e ⊆ f := Finset.subset_insert _ _
  have hfe : f ≠ e := fun eq => hu (eq ▸ Finset.mem_insert_self u e)
  have hfx : f ∉ X := fun hf => hx (hX.2 _ hf _ he hef)
  have hsub : X ⊆ Y := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hey : e ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfy : f ∈ Y := Finset.mem_insert_self _ _
  have hsc {t : Finset (Fin m)} (ht : t.Nonempty) (htf : t ⊆ f) : t ∈ Y := by
    by_cases es : t = e
    · exact es ▸ hey
    by_cases fs : t = f
    · exact fs ▸ hfy
    exact hsub (old_subface hX hfacets ht htf es fs)
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hx (eq ▸ hey)⟩, hey, ?_,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hf : f ∉ insert e X := by simp [hfe, hfx]
    change (insert f (insert e X)).card = X.card + 2
    rw [Finset.card_insert_of_notMem hf, Finset.card_insert_of_notMem hx]
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.insert_nonempty _ _
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact he
    exact hX.1 _ hs
  · intro s hs t ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht hts
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hsc ht (hts.trans hef)
    exact hsub (hX.2 _ hs _ ht hts)
  · obtain ⟨s, hs, hscard⟩ := hd.1
    exact ⟨s, hsub hs, hscard⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · change f.card ≤ n + 1
      omega
    rcases Finset.mem_insert.mp hs with rfl | hs
    · omega
    exact hd.2 _ hs
  · apply acyclic_free_pair hX ha he hx hu
    intro t ht hc hne
    have htpos : t.Nonempty := Finset.card_pos.mp (hc ▸ Finset.card_pos.mpr he)
    apply old_subface hX hfacets htpos ht hne
    intro eq
    change t = f at eq
    rw [eq, hfc] at hc
    omega
  · intro htwo v
    refine ⟨?_, fun hv => hsub hv⟩
    intro hv
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      change ({v} : Finset (Fin m)).card = f.card at hcardeq
      rw [Finset.card_singleton, hfc] at hcardeq
      omega
    rcases Finset.mem_insert.mp hv with h | hv
    · have hcardeq := congrArg Finset.card h
      rw [Finset.card_singleton] at hcardeq
      omega
    exact hv

/-- Adding a missing ridge reduces the missing ridge set by precisely that element.
The facet assumption is stated on cardinality-`n` subsets, for counting arguments. -/
theorem expand_missing_ridge {m n : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m}
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (hn : 2 ≤ n) (he : e.card = n) (hx : e ∉ X) (hu : u ∉ e)
    (hother : ∀ t : Finset (Fin m), t ⊆ insert u e → t.card = n → t ≠ e → t ∈ X) :
    let Y := insert (insert u e) (insert e X)
    X ⊂ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      (∀ v : Fin m, {v} ∈ Y ↔ {v} ∈ X) ∧
      Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ Y) =
        (Finset.univ.filter (fun t : Finset (Fin m) => t.card = n ∧ t ∉ X)).erase e := by
  classical
  let f := insert u e
  have hfc : f.card = n + 1 := by rw [Finset.card_insert_of_notMem hu, he]
  have hepos : e.Nonempty := Finset.card_pos.mp (by omega)
  have hfacets (v : Fin m) (hv : v ∈ e) : f.erase v ∈ X := by
    apply hother _ (Finset.erase_subset _ _)
    · have hvf : v ∈ f := Finset.mem_insert_of_mem hv
      rw [Finset.card_erase_of_mem hvf, hfc]
      omega
    · have huv : u ≠ v := fun eq => hu (eq ▸ hv)
      have hum : u ∈ f.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_insert_self _ _⟩
      exact fun eq => hu (eq ▸ hum)
  obtain ⟨hsub, _, _, hy, hyd, hya, hverts⟩ :=
    expand_free_pair hX hd ha hepos hx hu he.le hfacets
  refine ⟨hsub, hy, hyd, hya, hverts (by omega), ?_⟩
  ext t
  by_cases hs : t.card = n
  · have htf : t ≠ insert u e := fun eq => by
      change t = f at eq
      rw [eq, hfc] at hs
      omega
    simp [hs, htf, not_or]
  · simp [hs]

end W01MO364725.GeneralExpansion
