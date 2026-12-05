import StoppingIncidence

/-! Quantitative localization when lower faces of a deficient component are absent. -/
namespace W112.ComponentStars
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

private def extensions {m : ℕ} (f : Face m) : Family m := fᶜ.image (fun v => insert v f)

private theorem three_stars {m n : ℕ} {C : Family m} {a b c : Face m}
    (room : n≤ m) (pos : 1≤n) (hac : a.card=n-1) (hbc : b.card=n-1) (hcc : c.card=n-1)
    (hab : a≠b) (hac' : a≠c) (hbc' : b≠c)
    (sa : extensions a ⊆ C) (sb : extensions b ⊆ C) (sc : extensions c ⊆ C) :
    3*(m-n) ≤ C.card := by
  classical
  let A := (aᶜ.image (fun vertex => insert vertex a))
  let B := (bᶜ.image (fun vertex => insert vertex b))
  let D := (cᶜ.image (fun vertex => insert vertex c))
  have hab1 : (A ∩ B).card ≤ 1 := at_most_one_overlap (hac.trans hbc.symm) hab
  have hac1 : (A ∩ D).card ≤ 1 := at_most_one_overlap (hac.trans hcc.symm) hac'
  have hbc1 : (B ∩ D).card ≤ 1 := at_most_one_overlap (hbc.trans hcc.symm) hbc'
  have hsub : (A ∪ B) ∩ D ⊆ (A ∩ D) ∪ (B ∩ D) := by
    intro t ht
    obtain ⟨htab, htc⟩ := Finset.mem_inter.mp ht
    rcases Finset.mem_union.mp htab with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, htc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, htc⟩)
  have hi := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter (A ∪ B) D
  have htotal : (A ∪ B ∪ D).card ≤ C.card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.union_subset sa sb) sc)
  have haC : A.card = m - (n - 1) := (card_enlargements a).trans (by rw [hac])
  have hbC : B.card = m - (n - 1) := (card_enlargements b).trans (by rw [hbc])
  have hcC : D.card = m - (n - 1) := (card_enlargements c).trans (by rw [hcc])
  omega

/-- If one component contains a ridge sitting over an absent lower face,
that lower face and two stopping neighbors force their complete physical
stars into this same component. -/
theorem cost_of_absent_lower {m n p : ℕ} {Y C : Family m}
    (hp : 3≤p) (pn : p≤n) (room : 2≤ m-p) (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y)
    (maximal : ∀ Z : Family m,Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (isol : W112.StoppingComponents.Isolated C Y p)
    {t r : Face m} (ht : t∈C) (rt : r⊆t) (dr : r.card=p-1) (out : r∉Y) :
    3*(m-p) ≤ C.card := by
  classical
  have shift : p-2+1=p-1 := by omega
  have stop : Stopping (missing Y (p-1)) := by
    have st := missing_stops (d:=p-2) hY hd ha (by omega) maximal
    rwa [shift] at st
  have starSub (f z : Face m) (df : f.card=p-1) (missingF : f∉Y) (hz : z∈C) (fz : f⊆z) :
      extensions f ⊆ C := by
    intro s hs
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hs
    have vf := Finset.mem_compl.mp hv
    have ds : s.card=p := by rw [←eq,Finset.card_insert_of_notMem vf,df];omega
    have fs : f⊆s := eq ▸ Finset.subset_insert _ _
    have missingS : s∈missing Y p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ds,fun yes =>
      missingF (hY.2 _ yes _ (Finset.card_pos.mp (by omega)) fs)⟩
    have upper : z ∪ s ⊆ insert v z := by
      rw [←eq]
      exact Finset.union_subset (Finset.subset_insert _ _) (Finset.insert_subset
        (Finset.mem_insert_self _ _) (fz.trans (Finset.subset_insert _ _)))
    have d := (Finset.mem_filter.mp (isol.1 hz)).2.1
    have cap := (Finset.card_le_card upper).trans (Finset.card_insert_le v z)
    exact isol.2 z hz s missingS (by omega)
  have oldStar := starSub r t dr out ht rt
  have memR : r∈missing Y (p-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,dr,out⟩
  have ext : 1<rᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dr];omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp ext
  have ur := Finset.mem_compl.mp hu
  have vr := Finset.mem_compl.mp hv
  obtain ⟨a,am,ua,asub⟩ := stop r memR u ur
  obtain ⟨b,bm,vb,bsub⟩ := stop r memR v vr
  obtain ⟨da,ax⟩ := (Finset.mem_filter.mp am).2
  obtain ⟨db,bx⟩ := (Finset.mem_filter.mp bm).2
  have ab : a≠b := fun eq => (Finset.mem_insert.mp (bsub (eq ▸ ua))).elim uv ur
  exact three_stars (by omega) (by omega) dr da db
    (fun eq => ur (eq ▸ ua)) (fun eq => vr (eq ▸ vb)) ab oldStar
    (starSub a _ da ax (oldStar (Finset.mem_image.mpr ⟨u,hu,rfl⟩)) asub)
    (starSub b _ db bx (oldStar (Finset.mem_image.mpr ⟨v,hv,rfl⟩)) bsub)


/-- Every nonempty isolated deficient component of a maximal extension has
at least 3(m-p) members, with no completeness requirement below p. -/
theorem cost_of_isolated {m n p : ℕ} {Y C : Family m}
    (hp : 2≤p) (pn : p≤n) (room : 2≤ m-p) (hY : IsComplex Y)
    (hd : HasDim Y n) (ha : Acyclic Y) (vertices : ∀ v : Fin m,{v}∈Y)
    (maximal : ∀ Z : Family m,Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (isol : W112.StoppingComponents.Isolated C Y p) (occupied : C.Nonempty) :
    3*(m-p) ≤ C.card := by
  classical
  by_cases localBoundary : ∀ e∈C, ∀ s : Face m, s ⊆ e → s.card=p-1 → s∈Y
  · obtain ⟨e,he⟩ := occupied
    obtain ⟨T,dt,odd⟩ := W112.StoppingIncidence.odd_at_face hp ha (localBoundary e he) isol.1 he
    have degrees (s : Face m) (hs : s∈C) : s.card=p := (Finset.mem_filter.mp (isol.1 hs)).2.1
    have shift : p-1+1=p := by omega
    have allstop : Stopping (missing Y p) := by
      have st := missing_stops (d:=p-1) hY hd ha (by omega) maximal
      rwa [shift] at st
    have stop : Stopping C := by
      intro t ht j off
      obtain ⟨q,hq,jq,qs⟩ := allstop t (isol.1 ht) j off
      have cap := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j t) qs)
      rw [Finset.card_insert_of_notMem off,degrees t ht] at cap
      exact ⟨q,isol.2 t ht q hq cap,jq,qs⟩
    have noStar (r : Face m) (dr : r.card=p-1) :
        ∃ v : Fin m,v∉r ∧ insert v r∉C := by
      by_contra! full
      have outside : 0<rᶜ.card := by rw [Finset.card_compl,Fintype.card_fin,dr];omega
      obtain ⟨u,hu⟩ := Finset.card_pos.mp outside
      have ur := Finset.mem_compl.mp hu
      have facets := localBoundary (insert u r) (full u ur)
      obtain ⟨v,vr,old⟩ := W112.StoppingComponents.local_filler (d:=p-1) (by omega)
        ha dr ur facets
      exact (Finset.mem_filter.mp (isol.1 (full v vr))).2.2 old
    exact (W112.StoppingIncidence.cost_without_star hp room degrees noStar stop dt odd).1
  · push Not at localBoundary
    obtain ⟨e,he,r,re,dr,absent⟩ := localBoundary
    have p3 : 3≤p := by
      by_contra! small
      obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show r.card=1 by omega)
      exact absent (eq ▸ vertices v)
    exact cost_of_absent_lower p3 pn room hY hd ha maximal isol he re dr absent

/-- On the initial mesh one may have arbitrarily many missing faces. It is
enough that each target-layer component separately has fewer than 3(m-p)
members. This applies to either hard reduction and the registered root. -/
theorem extend_layer_of_three_density_components {m n p : ℕ} {X : Family m}
    (hp : 2≤p) (pn : p≤n) (room : 2≤ m-p) (hX : IsComplex X) (hd : HasDim X n)
    (ha : Acyclic X) (vertices : ∀ v : Fin m,{v}∈X)
    (small : ∀e∈missing X p, ∃C : Family m, e∈C ∧ W112.StoppingComponents.Isolated C X p ∧
      C.card<3*(m-p)) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=p → e∈Y := by
  classical
  let F := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra miss
  have current : e∈missing Y p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have inc : missing Y p ⊆ missing X p := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  obtain ⟨C,ec,closed,few⟩ := small e (inc current)
  let D := C ∩ missing Y p
  have keep : W112.StoppingComponents.Isolated D Y p := by
    refine ⟨Finset.inter_subset_right,?_⟩
    intro f hf q hq near
    exact Finset.mem_inter.mpr ⟨closed.2 f (Finset.mem_inter.mp hf).1 q (inc hq) near,hq⟩
  have bound := cost_of_isolated hp pn room hY dy ay (fun v => grow (vertices v)) maximal keep
    ⟨e,Finset.mem_inter.mpr ⟨ec,current⟩⟩
  have cap : D.card≤C.card := Finset.card_le_card Finset.inter_subset_left
  omega


end W112.ComponentStars
