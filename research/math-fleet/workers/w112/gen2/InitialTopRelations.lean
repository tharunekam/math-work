import InitialColumnBasis

/-! Actual integral relations among the old chamber columns in the initial
marking chart, expressed using top-dimensional chains of the original complex. -/
namespace W112.InitialTopRelations
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.InitialMarkedExact W112.InitialColumnBasis

variable {m p : ℕ}

private theorem supported_coface {c : Face m → ℤ} {r : Face m} (nz : bd c r≠0) :
    ∃ j : Fin m,j∉r ∧ c (insert j r)≠0 := by
  classical
  by_contra none
  apply nz
  apply Finset.sum_eq_zero
  intro j hj
  have fresh := (Finset.mem_sdiff.mp hj).2
  have empty : c (insert j r)=0 := by by_contra ne; exact none ⟨j,fresh,ne⟩
  rw [empty,mul_zero]

/-- The full integral kernel on old chamber columns is the restriction of
actual boundaries of the original top chains. Link faces may be included as
zero columns and their coefficients are recovered by tops through the mark. -/
theorem old_kernel_iff {X : Family m} (v : Fin m) (hX : IsComplex X) (ac : Acyclic X)
    {c : Face m → ℤ} (hc : IsChain X p c) (offC : ∀ T,v∈T → c T=0) :
    (∀ r : Face m,v∉r → insert v r∉X → bd c r=0) ↔
      ∃ d : Face m → ℤ,IsChain X (p+1) d ∧ ∀ T,v∉T → bd d T=c T := by
  classical
  constructor
  · intro closed
    let u := cone v (bd c)
    have hu : IsChain X p u := by
      intro s ne
      have vs : v∈s := by by_contra off; exact ne (by simp [u,cone,off])
      have hit : bd c (s.erase v)≠0 := fun zero => ne (by simp [u,cone,vs,zero])
      have sx : s∈X := by
        by_contra out
        exact hit (closed _ (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase vs]))
      obtain ⟨j,fresh,nz⟩ := supported_coface hit
      have size := (hc _ nz).2
      rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_of_mem vs] at size
      have pos := Finset.card_pos.mpr (Finset.nonempty_of_mem vs)
      exact ⟨sx,by omega⟩
    let z : Face m → ℤ := fun s => c s+(-1)*u s
    have cz : IsChain X p z := by
      intro s ne
      by_cases zero : c s=0
      · exact hu s (fun empty => ne (by simp [z,zero,empty]))
      · exact hc s zero
    have zz (r : Face m) : bd z r=0 := by
      change bd (fun s => c s+(-1)*cone v (bd c) s) r=0
      rw [bd_add_mul,cone_boundary_of_cycle v (bd c) (bd_bd c)]
      ring
    obtain ⟨d,hd,fill⟩ := ac p z cz zz
    refine ⟨d,hd,?_⟩
    intro T off
    rw [fill]
    simp [z,u,cone,off]
  · rintro ⟨d,hd,old⟩ r off missing
    have zero := bd_bd d r
    rw [←zero]
    apply Finset.sum_congr rfl
    intro a _
    by_cases av : a=v
    · subst a
      have nil : bd d (insert v r)=0 := by
        by_contra nz
        exact missing ((boundary_is_chain hX hd) _ nz).1
      rw [offC _ (Finset.mem_insert_self _ _),nil]
    · have va : v∉insert a r := fun yes => (Finset.mem_insert.mp yes).elim (Ne.symm av) off
      rw [old _ va]

/-- The original conclusion whenever one vertex belongs to every top facet.
No lower layer, rank, or local incidence bound is assumed. -/
theorem registered_if_all_tops_meet {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X)
    (meet : ∀ H∈X,H.card=p+2 → v∈H) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  classical
  let J := X.filter (fun T => v∉T ∧ T.card=p+1 ∧ insert v T∉X)
  have domain (T : Face m) (hit : T∈J) : T∈X ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉X :=
    Finset.mem_filter.mp hit
  apply registered_of_initial_columns v hX dimX ac domain
  constructor
  · intro c hc offC
    let d : Face m → ℤ := fun T => if insert v T∈X then 0 else c T
    have hd : IsChain J p d := by
      intro T ne
      have fresh : insert v T∉X := by intro yes; exact ne (by simp [d,yes])
      have nz : c T≠0 := fun z => ne (by simp [d,z])
      have off : v∉T := fun yes => nz (offC T yes)
      have h := hc T nz
      exact ⟨Finset.mem_filter.mpr ⟨h.1,off,h.2,fresh⟩,h.2⟩
    refine ⟨d,hd,?_⟩
    intro r _ missing
    apply Finset.sum_congr rfl
    intro a _
    have out : insert v (insert a r)∉X := fun yes => missing (hX.2 _ yes _ (Finset.insert_nonempty _ _)
      (Finset.insert_subset_insert _ (Finset.subset_insert a r)))
    simp [d,out]
  · intro c hc zero
    have old : IsChain X p c := fun t ne => ⟨(domain _ (hc t ne).1).1,(hc t ne).2⟩
    have marked (T : Face m) (vt : v∈T) : c T=0 := by
      by_contra ne
      exact (domain _ (hc T ne).1).2.1 vt
    obtain ⟨d,hd,matchOld⟩ := (old_kernel_iff v hX ac old marked).1 zero
    have apex (s : Face m) (off : v∉s) : d s=0 := by
      by_contra ne
      exact off (meet _ (hd s ne).1 (hd s ne).2)
    intro T
    by_contra nz
    obtain ⟨_,off,_,missing⟩ := domain _ (hc T nz).1
    have deq := bd_apex_supported v d apex off
    have no : d (insert v T)=0 := by by_contra ne; exact missing (hd _ ne).1
    rw [matchOld _ off,no,mul_zero] at deq
    exact nz deq

#print axioms W112.InitialTopRelations.old_kernel_iff
#print axioms W112.InitialTopRelations.registered_if_all_tops_meet

end W112.InitialTopRelations
