import MissingCoboundary

/-! Physical missing hyperedges that admit one color for each vertex of a face. -/
namespace W112.RainbowFaces
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- Every coface of an occupied n-colored stopped n-layer contains exactly
two missing members. The second is forced by the repeated color. -/
theorem two_on_coface {m p : ℕ} {C : Family m} (color : Fin m → Fin p)
    (degree : ∀ s∈C,s.card=p) (rainbow : ∀ s∈C,Set.InjOn color (↑s : Set (Fin m)))
    (stop : Stopping C) {T : Face m} (dT : T.card=p+1)
    (hit : (C.filter (· ⊆ T)).Nonempty) : (C.filter (· ⊆ T)).card=2 := by
  classical
  obtain ⟨s,hs⟩ := hit
  obtain ⟨sc,sT⟩ := Finset.mem_filter.mp hs
  have ds := degree s sc
  have outside : ¬T⊆s := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨z,zT,zs⟩ := Finset.not_subset.mp outside
  have expand : insert z s=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset zT sT)
    (by rw [Finset.card_insert_of_notMem zs,ds,dT])
  have allc : s.image color=Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_image_of_injOn (rainbow s sc),ds,Finset.card_univ,Fintype.card_fin])
  have image : color z∈s.image color := by rw [allc]; exact Finset.mem_univ _
  obtain ⟨x,xs,same⟩ := Finset.mem_image.mp image
  have xT := sT xs
  have distinct : x≠z := fun eq => zs (eq ▸ xs)
  obtain ⟨q,qC,zq,qs⟩ := stop s sc z zs
  have qT : q⊆T := expand ▸ qs
  have classify (f : Face m) (cf : f∈C) (fT : f⊆T) :
      f=s ∨ f=T.erase x := by
    have df := degree f cf
    by_cases zf : z∈f
    · right
      have xf : x∉f := fun h => distinct ((rainbow f cf) h zf same)
      have sub : f⊆T.erase x := by
        intro u hu
        exact Finset.mem_erase.mpr ⟨fun e => xf (e ▸ hu),fT hu⟩
      exact Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_erase_of_mem xT,dT,df]; omega)
    · left
      have sub : f⊆s := by
        intro u hu
        have h := fT hu
        rw [←expand] at h
        exact (Finset.mem_insert.mp h).resolve_left (fun e => zf (e ▸ hu))
      exact Finset.eq_of_subset_of_card_le sub (by rw [ds,df])
  have qne : q≠s := fun eq => zs (eq ▸ zq)
  have qeq := (classify q qC qT).resolve_left qne
  have shape : C.filter (· ⊆ T)={s,q} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨cf,ft⟩
      rcases classify f cf ft with eq | eq
      · exact Or.inl eq
      · exact Or.inr (eq.trans qeq.symm)
    · rintro (rfl | rfl)
      · exact ⟨sc,sT⟩
      · exact ⟨qC,qT⟩
  rw [shape]
  simp [Ne.symm qne]

/-- A maximal extension has complete preceding layer as soon as all target
faces containing one fixed pair are already present. -/
theorem lower_of_complete_pair {m n : ℕ} {Y : Family m} (hn : 2≤n) (room : n≤ m)
    (complex : IsComplex Y) (dim : HasDim Y n) (ac : Acyclic Y) (a b : Fin m)
    (pair : ∀ T : Face m,T.card=n → a∈T → b∈T → T∈Y)
    (maximal : ∀ Z : Family m,Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Face m) (de : e.card=n-1) : e∈Y := by
  classical
  by_contra miss
  have prior : Stopping (missing Y (n-1)) := by
    have st := missing_stops (d:=n-2) complex dim ac (by omega) maximal
    rwa [show n-2+1=n-1 by omega] at st
  have base : e∈missing Y (n-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have pick : ∃ q∈missing Y (n-1),a∈q := by
    by_cases ae : a∈e
    · exact ⟨e,base,ae⟩
    · obtain ⟨q,qm,aq,_⟩ := prior _ base a ae
      exact ⟨q,qm,aq⟩
  obtain ⟨q,qm,aq⟩ := pick
  obtain ⟨dq,qout⟩ := (Finset.mem_filter.mp qm).2
  have choice : ∃ j : Fin m,j∉q ∧ b∈insert j q := by
    by_cases bq : b∈q
    · have positive : 0<qᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dq]; omega
      obtain ⟨j,hj⟩ := Finset.card_pos.mp positive
      exact ⟨j,Finset.mem_compl.mp hj,Finset.mem_insert_of_mem bq⟩
    · exact ⟨b,bq,Finset.mem_insert_self _ _⟩
  obtain ⟨j,jq,bj⟩ := choice
  have yes := pair (insert j q) (by rw [Finset.card_insert_of_notMem jq,dq]; omega)
    (Finset.mem_insert_of_mem aq) bj
  exact qout (complex.2 _ yes _ ⟨a,aq⟩ (Finset.subset_insert _ _))

/-- A proper n-coloring of the cooccurrence graph of the originally
missing n-element faces guarantees the full registered extension. -/
theorem registered_of_n_colors {m n : ℕ} {X : Family m} (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X) (vertices : ∀v : Fin m,{v}∈X)
    (color : Fin m → Fin n) (proper : ∀s∈missing X n,Set.InjOn color (↑s : Set (Fin m))) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s∈Y := by
  classical
  by_cases small : m≤n+3
  · exact small_codimension_extension small hn hX hd ha
  by_cases one : n=1
  · subst n
    exact dimension_one X hX hd vertices ha
  let F := Finset.univ.filter (fun Y : Family m => X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have first : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,first⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  have monotone : missing Y n ⊆ missing X n := by
    intro s hs
    obtain ⟨ds,out⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun h => out (grow h)⟩
  have duplicate : ∃ a b : Fin m,a≠b ∧ color a=color b := by
    by_contra no
    have inj : Function.Injective color := by
      intro a b ab
      by_contra ne
      exact no ⟨a,b,ne,ab⟩
    have count := Fintype.card_le_of_injective color inj
    simp only [Fintype.card_fin] at count
    omega
  obtain ⟨a,b,ne,ab⟩ := duplicate
  have pair (T : Face m) (dt : T.card=n) (atT : a∈T) (bt : b∈T) : T∈Y := by
    by_contra missingT
    have mt : T∈missing Y n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,missingT⟩
    exact ne ((proper T (monotone mt)) atT bt ab)
  have lower := lower_of_complete_pair (by omega : 2≤n) (by omega : n≤ m) hY dy ay a b pair maximal
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra miss
  have occupied : (missing Y n).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩⟩
  obtain ⟨T,dt,odd⟩ := W112.StoppingIncidence.odd_in_subfamily (by omega : 2≤n) ay lower Finset.Subset.rfl occupied
  have stop : Stopping (missing Y n) := by
    have st := missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [show n-1+1=n by omega] at st
  obtain ⟨j,parity⟩ := odd
  unfold W112.StoppingIncidence.occupancy at parity
  have pos : 0<((missing Y n).filter (· ⊆ T)).card := by omega
  have two := two_on_coface color (fun _ h => (Finset.mem_filter.mp h).2.1)
    (fun s h => proper s (monotone h)) stop dt (Finset.card_pos.mp pos)
  omega

#print axioms W112.RainbowFaces.registered_of_n_colors

end W112.RainbowFaces
