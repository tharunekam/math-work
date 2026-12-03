import OMAReductions.R_mo_364725_R1

namespace W01MO364725.ConeCollapse

open OMA.S_mo_364725 OMA.R_mo_364725_R1

/-- When a chain is supported on faces containing a, its boundary on any
face avoiding a has a single possible contribution. -/
theorem bd_apex_supported {m : ℕ} (a : Fin m) (c : Finset (Fin m) → ℤ)
    (hs : ∀ s : Finset (Fin m), a ∉ s → c s = 0)
    {r : Finset (Fin m)} (hr : a ∉ r) :
    bd c r = sgn (insert a r) a * c (insert a r) := by
  classical
  unfold bd
  apply Finset.sum_eq_single a
  · intro v _ hne
    have hn : a ∉ insert v r := fun h => (Finset.mem_insert.mp h).elim hne.symm hr
    simp [hs _ hn]
  · simp [hr]

/-- Every complex closed under adjoining a fixed apex is integrally acyclic. -/
theorem acyclic_cone {m : ℕ} {X : Finset (Finset (Fin m))}
    (a : Fin m) (hcone : ∀ s ∈ X, insert a s ∈ X) : Acyclic X := by
  classical
  intro p c hc hz
  let d : Finset (Fin m) → ℤ := fun s => if a ∈ s then sgn s a * c (s.erase a) else 0
  have hdout (s : Finset (Fin m)) (hs : a ∉ s) : d s = 0 := by simp [d,hs]
  have hdoff (r : Finset (Fin m)) (hr : a ∉ r) : bd d r = c r := by
    rw [bd_apex_supported a d hdout hr]
    simp only [d,Finset.mem_insert_self,ite_true,Finset.erase_insert hr,←mul_assoc,sgn_square,one_mul]
  refine ⟨d, ?_, ?_⟩
  · intro s hs
    have has : a ∈ s := by by_contra h; exact hs (hdout s h)
    have hcs : c (s.erase a) ≠ 0 := fun h => hs (by simp [d,has,h])
    obtain ⟨hm,hcard⟩ := hc _ hcs
    have hne := Finset.card_pos.mpr (show s.Nonempty from ⟨a,has⟩)
    rw [Finset.card_erase_of_mem has] at hcard
    exact ⟨by simpa [Finset.insert_erase has] using hcone _ hm, by omega⟩
  · intro s
    by_cases has : a ∈ s
    · let z : Finset (Fin m) → ℤ := fun r => bd d r + (-1) * c r
      have hzs (r : Finset (Fin m)) (hr : a ∉ r) : z r = 0 := by simp [z,hdoff r hr]
      have hcl (r : Finset (Fin m)) : bd z r = 0 := by
        change bd (fun t => bd d t + (-1) * c t) r = 0
        rw [bd_add_mul,bd_bd,hz]; ring
      have h := bd_apex_supported a z hzs (Finset.notMem_erase a s)
      rw [hcl,Finset.insert_erase has] at h
      have hh := congrArg (sgn s a * ·) h
      have hz0 : z s = 0 := by simpa [←mul_assoc,sgn_square] using hh.symm
      change bd d s + (-1) * c s = 0 at hz0
      omega
    · exact hdoff s has

/-- An integral filling supported in an elementary expansion can be pulled back
by subtracting the signed boundary of the newly introduced coface. -/
theorem acyclic_of_free_pair {m : ℕ} {X : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m} (hX : IsComplex X)
    (he : e.Nonempty) (hx : e ∉ X) (hu : u ∉ e)
    (hfacets : ∀ s : Finset (Fin m), s ⊆ insert u e → s.card = e.card → s ≠ e → s ∈ X)
    (ha : Acyclic (insert (insert u e) (insert e X))) : Acyclic X := by
  classical
  let f := insert u e
  let B := bd (fun s => if f = s then (1 : ℤ) else 0)
  let sign := sgn f u
  have hsign : sign * sign = 1 := sgn_square _ _
  have hbe : B e = sign := bd_unit_insert e hu
  have hfcard : f.card = e.card+1 := Finset.card_insert_of_notMem hu
  intro p c hc hz
  have hcin : IsChain (insert f (insert e X)) p c := fun s hs =>
    ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hc s hs).1), (hc s hs).2⟩
  obtain ⟨d,hd,hdb⟩ := ha p c hcin hz
  have hce : c e = 0 := by by_contra h; exact hx (hc e h).1
  have hdf : d f = 0 := by
    have h := bd_at_free hX he hx hu d hd
    rw [hdb,hce] at h
    change 0 = sign * d f at h
    have hh := congrArg (sign * ·) h
    simpa [←mul_assoc,hsign] using hh.symm
  let k := -(sign * d e)
  let d' := fun s => d s + k * B s
  have hde : d' e = 0 := by
    change d e + -(sign * d e) * B e = 0
    rw [hbe]
    calc
      _ = d e - (sign * sign) * d e := by ring
      _ = 0 := by rw [hsign]; ring
  refine ⟨d', ?_, ?_⟩
  · intro s hs
    have hse : s ≠ e := fun h => hs (h ▸ hde)
    by_cases hds : d s = 0
    · have hB : B s ≠ 0 := fun h => hs (by simp [d',hds,h])
      have hdE : d e ≠ 0 := fun h => hs (by simp [d',k,hds,h])
      obtain ⟨hsub,hcard⟩ := bd_unit_support hB
      have hec := (hd e hdE).2
      have hsc : s.card = e.card := by omega
      exact ⟨hfacets s hsub hsc hse,hsc.trans hec⟩
    · obtain ⟨hm,hsc⟩ := hd s hds
      rcases Finset.mem_insert.mp hm with hsf | hm
      · exact False.elim (hds (hsf ▸ hdf))
      · exact ⟨(Finset.mem_insert.mp hm).resolve_left hse,hsc⟩
  · intro s
    change bd (fun t => d t + k * B t) s = c s
    rw [bd_add_mul,hdb,bd_bd,mul_zero,add_zero]

/-- Removing a free pair from a finite integral-acyclic complex preserves its
nonempty-face convention and integral acyclicity. -/
theorem collapse_free_pair {m : ℕ} {Y : Finset (Finset (Fin m))}
    {e : Finset (Fin m)} {u : Fin m} (hY : IsComplex Y) (ha : Acyclic Y)
    (he : e.Nonempty) (hu : u ∉ e) (hf : insert u e ∈ Y)
    (hco : ∀ t ∈ Y, e ⊆ t → t=e ∨ t=insert u e) :
    IsComplex ((Y.erase e).erase (insert u e)) ∧ Acyclic ((Y.erase e).erase (insert u e)) := by
  classical
  let f := insert u e
  let X := (Y.erase e).erase f
  have hfy : f ∈ Y := hf
  have hey : e ∈ Y := hY.2 _ hf _ he (Finset.subset_insert _ _)
  have hX : IsComplex X := by
    refine ⟨?_, ?_⟩
    · intro s hs
      exact hY.1 s (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
    · intro s hs t ht hts
      obtain ⟨hsf,hse,hsy⟩ := (by simpa only [X,Finset.mem_erase] using hs :
        s ≠ f ∧ s ≠ e ∧ s ∈ Y)
      have hno : ¬ e ⊆ s := fun h => (hco s hsy h).elim hse hsf
      have hte : t ≠ e := fun eq => hno (eq ▸ hts)
      have htf : t ≠ f := by
        intro eq
        have hfs : f ⊆ s := eq ▸ hts
        exact hno ((Finset.subset_insert u e).trans hfs)
      exact Finset.mem_erase.mpr ⟨htf,Finset.mem_erase.mpr ⟨hte, hY.2 _ hsy _ ht hts⟩⟩
  have hx : e ∉ X := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hfc : f.card = e.card+1 := Finset.card_insert_of_notMem hu
  have hfacets (s : Finset (Fin m)) (hs : s ⊆ insert u e) (hc : s.card=e.card) (hne : s≠e) : s∈X := by
    have hneF : s ≠ f := fun eq => by have := congrArg Finset.card eq; omega
    have hpos := Finset.card_pos.mpr he
    exact Finset.mem_erase.mpr ⟨hneF, Finset.mem_erase.mpr ⟨hne,
      hY.2 _ hf _ (Finset.card_pos.mp (by omega)) hs⟩⟩
  have hrev : insert f (insert e X) = Y := by
    ext s
    by_cases hsf : s=f
    · subst s; simp [hfy]
    by_cases hse : s=e
    · subst s; simp [hey]
    simp [X,hsf,hse]
  refine ⟨hX, acyclic_of_free_pair hX he hx hu hfacets ?_⟩
  change Acyclic (insert f (insert e X))
  rwa [hrev]

end W01MO364725.ConeCollapse
