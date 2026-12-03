import CodimThree

namespace W01MO364725.CodimSmall

open OMA.S_mo_364725 OMA.R_mo_364725_R1 W01MO364725.CodimThree W01MO364725.ConeCollapse

/-- With just n+1 vertices, a face of dimension n already contains every vertex. -/
theorem codim_one_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+1) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  refine ⟨X,Finset.Subset.rfl,hX,hd,ha,?_⟩
  obtain ⟨f,hf,hfc⟩ := hd.1
  have hfull : f=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hm,hfc])
  intro s hs
  exact hX.2 _ (hfull ▸ hf) s (Finset.card_pos.mp (by omega)) (Finset.subset_univ _)

/-- Acyclicity rules out the whole oriented boundary of the (n+1)-simplex. -/
theorem missing_opposite {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+2) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ r : Fin m, Finset.univ.erase r ∉ X := by
  classical
  by_contra! hall
  let U : Finset (Fin m) := Finset.univ
  let b : Finset (Fin m) → ℤ := fun s => if U=s then 1 else 0
  have hU : U.card=m := by simp [U]
  have hchain : IsChain X n (bd b) := by
    intro t ht
    have hsize := (bd_unit_support ht).2
    have htc : t.card=n+1 := by omega
    refine ⟨?_,htc⟩
    have hex : ∃ r : Fin m, r ∉ t := by
      by_contra! all
      have heq := Finset.eq_univ_of_forall all
      have hc := congrArg Finset.card heq
      simp only [Finset.card_univ,Fintype.card_fin] at hc
      omega
    obtain ⟨r,hr⟩ := hex
    have heq : t=Finset.univ.erase r := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun eq => hr (eq ▸ hx),Finset.mem_univ _⟩
      · simp [hm,htc]
    exact heq ▸ hall r
  obtain ⟨z,hz,hzb⟩ := ha n (bd b) hchain (bd_bd b)
  have hzero (s : Finset (Fin m)) : z s=0 := by
    by_contra h
    obtain ⟨hs,hc⟩ := hz s h
    have hdim := hd.2 s hs
    omega
  let r : Fin m := ⟨0,by omega⟩
  have hval := bd_unit_insert (U.erase r) (Finset.notMem_erase r U)
  have hir : insert r (U.erase r)=U := Finset.insert_erase (Finset.mem_univ _)
  rw [hir] at hval
  change bd b (U.erase r)=sgn U r at hval
  have hvan : bd b (U.erase r)=0 := by rw [←hzb]; simp [bd,hzero]
  exact sign_ne_zero U r (hval.symm.trans hvan)

/-- When m=n+2, take the cone over the boundary of an absent n-simplex. -/
theorem codim_two_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m=n+2) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  classical
  obtain ⟨r,hr⟩ := missing_opposite hm hd ha
  let Y := Finset.univ.filter (fun s : Finset (Fin m) => s.Nonempty ∧ insert r s ≠ Finset.univ)
  have hsub : X ⊆ Y := by
    intro s hs
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX.1 s hs,?_⟩
    intro hfull
    apply hr
    have hc : (Finset.univ.erase r).card = n+1 := by simp [hm]
    apply hX.2 s hs _ (Finset.card_pos.mp (by omega))
    intro x hx
    have hxi : x ∈ insert r s := hfull ▸ Finset.mem_univ x
    exact (Finset.mem_insert.mp hxi).resolve_left (Finset.ne_of_mem_erase hx)
  refine ⟨Y,hsub,?_,?_,?_,?_⟩
  · refine ⟨fun s hs => (Finset.mem_filter.mp hs).2.1,?_⟩
    intro s hs t hne hts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne,?_⟩
    intro h
    apply (Finset.mem_filter.mp hs).2.2
    apply Finset.Subset.antisymm (Finset.subset_univ _)
    rw [←h]
    exact Finset.insert_subset_insert _ hts
  · obtain ⟨s,hs,hc⟩ := hd.1
    refine ⟨⟨s,hsub hs,hc⟩,?_⟩
    intro t ht
    have hi := (Finset.mem_filter.mp ht).2.2
    have hne : t ≠ Finset.univ := by
      intro he
      exact hi (by rw [he,Finset.insert_eq_of_mem (Finset.mem_univ r)])
    have hlt : t.card < (Finset.univ : Finset (Fin m)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hne⟩)
    simp only [Finset.card_univ,Fintype.card_fin] at hlt
    omega
  · apply acyclic_cone r
    intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_nonempty _ _,
      by simpa only [Finset.insert_idem] using (Finset.mem_filter.mp hs).2.2⟩
  · intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.card_pos.mp (by omega),?_⟩
    intro eq
    have hc := Finset.card_insert_le r t
    rw [eq,Finset.card_univ,Fintype.card_fin,ht] at hc
    omega

/-- The full integral extension theorem for at most n+3 vertices. -/
theorem small_codimension_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hm : m≤n+3) (hn : 0<n) (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card=n → s∈Y := by
  obtain ⟨s,_,hsc⟩ := hd.1
  have hlow : n+1 ≤ m := by simpa [hsc] using Finset.card_le_univ s
  by_cases h1 : m=n+1
  · exact codim_one_extension h1 hn hX hd ha
  by_cases h2 : m=n+2
  · exact codim_two_extension h2 hn hX hd ha
  exact codim_three_extension (by omega) hn hX hd ha

end W01MO364725.CodimSmall
