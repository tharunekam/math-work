import MarkedVertex

/-! Four marked missing faces cannot support a primitive physical obstruction. -/
namespace W112.MarkedVertexFive
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies W112.MarkedVertex

private theorem equal_cofaces {m p : ℕ} {r s T U : Face m} (hp : 2≤p)
    (dr : r.card=p-1) (ds : s.card=p-1) (dt : T.card=p) (du : U.card=p)
    (rs : r≠s) (rt : r⊆T) (st : s⊆T) (ru : r⊆U) (su : s⊆U) : T=U := by
  classical
  have external : ¬s⊆r := fun h => rs (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨x,xs,xr⟩ := Finset.not_subset.mp external
  have t : insert x r=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset (st xs) rt)
    (by rw [Finset.card_insert_of_notMem xr,dr,dt]; omega)
  have u : insert x r=U := Finset.eq_of_subset_of_card_le (Finset.insert_subset (su xs) ru)
    (by rw [Finset.card_insert_of_notMem xr,dr,du]; omega)
  exact t.symm.trans u

/-- Every physical marked vertex of a nonempty stopped missing layer above
a complete lower layer lies in at least five missing faces. -/
theorem five_at_vertex {m p : ℕ} {X : Family m} (v : Fin m) (hp : 2≤p)
    (ac : Acyclic X) (lower : ∀ r : Face m,r.card=p-1 → r∈X)
    (stop : Stopping (missing X p)) (occ : (missing X p).Nonempty) :
    5≤(missingLink X p v).card := by
  classical
  let L := missingLink X p v
  have grade (s : Face m) (hs : s∈L) : s.card=p-1 := (Finset.mem_filter.mp hs).2.1
  have three : 3≤L.card := three_at_vertex v hp ac lower stop occ
  by_contra small
  have cap : L.card≤4 := by change ¬5≤L.card at small; omega
  obtain ⟨T,dt,oldT,vt,oddT⟩ := odd_present_row hp ac lower (v:=v) (W:=L) Finset.Subset.rfl
    (Finset.card_pos.mp (by omega))
  let C := L.filter (· ⊆ T)
  change C.card%2=1 at oddT
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<C.card by omega)
  obtain ⟨rl,rt⟩ := Finset.mem_filter.mp hr
  obtain ⟨s,sl,st,ne⟩ := present_row_has_mate hp stop dt oldT vt rl rt
  have lowerC : 1<C.card := Finset.one_lt_card.mpr ⟨s,Finset.mem_filter.mpr ⟨sl,st⟩,r,hr,ne⟩
  have upperC : C.card≤L.card := Finset.card_filter_le _ _
  have triple : C.card=3 := by omega
  have rest : (L\C).card≤1 := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _ : C⊆L)]
    change L.card-C.card≤1
    rw [triple]
    omega
  have alternative (i : Face m) (ic : i∈C) :
      ∃ U : Face m,U.card=p ∧ i⊆U ∧ ∃ d∈L\C,d⊆U := by
    obtain ⟨il,it⟩ := Finset.mem_filter.mp ic
    have wc : 0<(L.erase i).card := by rw [Finset.card_erase_of_mem il]; omega
    obtain ⟨U,du,oldU,vu,oddU⟩ := odd_present_row hp ac lower (v:=v)
      (W:=L.erase i) (Finset.erase_subset i L) (Finset.card_pos.mp wc)
    have eqT : (L.erase i).filter (· ⊆ T)=C.erase i := by
      ext z
      simp only [C,Finset.mem_filter,Finset.mem_erase]
      tauto
    have different : T≠U := by
      intro e
      subst U
      rw [eqT,Finset.card_erase_of_mem ic,triple] at oddU
      omega
    let R := L.filter (· ⊆ U)
    have one : (R∩C).card≤1 := by
      by_contra h
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<(R∩C).card by omega)
      obtain ⟨ar,atc⟩ := Finset.mem_inter.mp ha
      obtain ⟨br,bc⟩ := Finset.mem_inter.mp hb
      obtain ⟨al,au⟩ := Finset.mem_filter.mp ar
      obtain ⟨bl,bu⟩ := Finset.mem_filter.mp br
      exact different (equal_cofaces hp (grade _ al) (grade _ bl) dt du ab
        (Finset.mem_filter.mp atc).2 (Finset.mem_filter.mp bc).2 au bu)
    have inc : R\C ⊆ L\C := by
      intro a ha
      obtain ⟨ar,off⟩ := Finset.mem_sdiff.mp ha
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ar).1,off⟩
    have rem := (Finset.card_le_card inc).trans rest
    have partition := Finset.card_sdiff_add_card_inter R C
    have nonzero : 0<((L.erase i).filter (· ⊆ U)).card := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp nonzero
    obtain ⟨ae,au⟩ := Finset.mem_filter.mp ha
    have al := Finset.mem_of_mem_erase ae
    obtain ⟨b,bl,bu,ba⟩ := present_row_has_mate hp stop du oldU vu al au
    have two : 1<R.card := Finset.one_lt_card.mpr
      ⟨b,Finset.mem_filter.mpr ⟨bl,bu⟩,a,Finset.mem_filter.mpr ⟨al,au⟩,ba⟩
    have pair : R.card=2 := by omega
    have iu : i⊆U := by
      by_contra out
      have eq : (L.erase i).filter (· ⊆ U)=R := by
        ext z
        simp only [R,Finset.mem_filter,Finset.mem_erase]
        constructor
        · rintro ⟨⟨_,hl⟩,hu⟩
          exact ⟨hl,hu⟩
        · rintro ⟨hl,hu⟩
          exact ⟨⟨fun e => out (e ▸ hu),hl⟩,hu⟩
      rw [eq,pair] at oddU
      omega
    obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(R\C).card by omega)
    exact ⟨U,du,iu,d,inc hd,(Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2⟩
  obtain ⟨_,_,_,d,rem,_⟩ := alternative r hr
  obtain ⟨dl,dc⟩ := Finset.mem_sdiff.mp rem
  have no : ¬d⊆T := fun h => dc (Finset.mem_filter.mpr ⟨dl,h⟩)
  obtain ⟨x,xd,xt⟩ := Finset.not_subset.mp no
  have core (i : Face m) (ic : i∈C) : d.erase x ⊆ i := by
    obtain ⟨U,du,iu,q,qr,qu⟩ := alternative i ic
    have eq : q=d := by
      by_contra ne
      have huge := Finset.one_lt_card.mpr ⟨q,qr,d,rem,ne⟩
      omega
    subst q
    obtain ⟨il,it⟩ := Finset.mem_filter.mp ic
    have xi : x∉i := fun h => xt (it h)
    have grown : insert x i=U := Finset.eq_of_subset_of_card_le (Finset.insert_subset (qu xd) iu)
      (by rw [Finset.card_insert_of_notMem xi,grade i il,du]; omega)
    intro z hz
    have hit := qu (Finset.mem_of_mem_erase hz)
    rw [←grown] at hit
    exact (Finset.mem_insert.mp hit).resolve_left (Finset.mem_erase.mp hz).1
  let K := (T.powersetCard (p-1)).filter (d.erase x ⊆ ·)
  have inc : C⊆K := by
    intro i ic
    obtain ⟨il,it⟩ := Finset.mem_filter.mp ic
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨it,grade i il⟩,core i ic⟩
  have gd := grade d dl
  have gd' : (d.erase x).card+1=p-1 := by rw [Finset.card_erase_of_mem xd,gd]; omega
  have two : K.card=2 := parent_card (by omega : T.card=(p-1)+1) gd' ((core r hr).trans rt)
  have last := Finset.card_le_card inc
  omega

/-- An original vertex with at most four missing n-element faces certifies
the registered full-layer extension in every dimension and codimension. -/
theorem registered_at_four_missing {m n : ℕ} {X : Family m} (v : Fin m) (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (vertices : ∀ j : Fin m,{j}∈X)
    (ha : Acyclic X) (few : (missingLink X n v).card≤4) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s∈Y := by
  apply registered_of_marked_cutoff v hn hX hd vertices ha few (by omega)
  intro _ hp ac lower stop occ
  exact five_at_vertex v hp ac lower stop occ

#print axioms W112.MarkedVertexFive.five_at_vertex
#print axioms W112.MarkedVertexFive.registered_at_four_missing

end W112.MarkedVertexFive
