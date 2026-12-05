import StoppingComponents

/-! Quantitative localization when lower faces of a deficient component are absent. -/
namespace W112.ComponentStars
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

private def extensions {m : ℕ} (f : Face m) : Family m := fᶜ.image (fun v => insert v f)

private theorem three_stars {m n : ℕ} {C : Family m} {a b c : Face m}
    (room : n≤m) (pos : 1≤n) (hac : a.card=n-1) (hbc : b.card=n-1) (hcc : c.card=n-1)
    (hab : a≠b) (hac' : a≠c) (hbc' : b≠c)
    (sa : extensions a ⊆ C) (sb : extensions b ⊆ C) (sc : extensions c ⊆ C) :
    3*(m-n) ≤ C.card := by
  classical
  let A := (aᶜ.image (fun vertex => insert vertex a))
  let B := (bᶜ.image (fun vertex => insert vertex b))
  let C := (cᶜ.image (fun vertex => insert vertex c))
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
  have htotal : (A ∪ B ∪ C).card ≤ C.card :=
    Finset.card_le_card (Finset.union_subset
      (Finset.union_subset sa sb) sc)
  have haC : A.card = m - (n - 1) := (card_enlargements a).trans (by rw [hac])
  have hbC : B.card = m - (n - 1) := (card_enlargements b).trans (by rw [hbc])
  have hcC : C.card = m - (n - 1) := (card_enlargements c).trans (by rw [hcc])
  omega

/-- If one component contains a ridge sitting over an absent lower face,
that lower face and two stopping neighbors force their complete physical
stars into this same component. -/
theorem cost_of_absent_lower {m n p : ℕ} {Y C : Family m}
    (hp : 3≤p) (pn : p≤n) (room : 2≤m-p) (hY : IsComplex Y)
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

end W112.ComponentStars
