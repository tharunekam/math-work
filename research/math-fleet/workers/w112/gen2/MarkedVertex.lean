import MissingCoboundary

/-! Physical binary projections at an individual original vertex. -/
namespace W112.MarkedVertex
open W112.StoppingFamilies W112.SecondWeight OMA.S_mo_364725 OMA.R_mo_364725_R2

def missingLink {m : ℕ} (X : Family m) (p : ℕ) (v : Fin m) : Family m :=
  Finset.univ.filter fun r => r.card=p-1 ∧ v∉r ∧ insert v r∉X

/-- Every nonempty marked coordinate selection has an odd physical row in
the old complex away from the marked vertex. -/
theorem odd_present_row {m p : ℕ} {X W : Family m} {v : Fin m} (hp : 2≤p)
    (ac : Acyclic X) (lower : ∀ r : Face m, r.card=p-1 → r∈X)
    (sub : W ⊆ missingLink X p v) (occupied : W.Nonempty) :
    ∃ T : Face m, T.card=p ∧ T∈X ∧ v∉T ∧ (W.filter (· ⊆ T)).card%2=1 := by
  classical
  have data (r : Face m) (hr : r∈W) :
      r.card=p-1 ∧ v∉r ∧ insert v r∉X := (Finset.mem_filter.mp (sub hr)).2
  obtain ⟨r,hr⟩ := occupied
  obtain ⟨dr,vr,_⟩ := data r hr
  have single : W.filter (· ⊆ insert v r)={r} := by
    ext s
    constructor
    · intro hs
      obtain ⟨sw,inside⟩ := Finset.mem_filter.mp hs
      have small : s⊆r := by
        intro x hx
        rcases Finset.mem_insert.mp (inside hx) with eq | h
        · exact False.elim ((data s sw).2.1 (eq ▸ hx))
        · exact h
      exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le small (by rw [dr,(data s sw).1]))
    · intro hs
      obtain rfl := Finset.mem_singleton.mp hs
      exact Finset.mem_filter.mpr ⟨hr,Finset.subset_insert _ _⟩
  have initial : insert v r ∈ W112.oddCofaces (p-1) W := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by rw [Finset.card_insert_of_notMem vr,dr],by simp [single]⟩
  by_contra absent
  apply W112.MissingCoboundary.no_missing_coboundary hp ac lower W (fun q h => (data q h).1) ⟨_,initial⟩
  intro T ht
  obtain ⟨dt,parity⟩ := (Finset.mem_filter.mp ht).2
  have size : T.card=p := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,?_⟩
  intro present
  have pos : 0<(W.filter (· ⊆ T)).card := by omega
  obtain ⟨s,hs⟩ := Finset.card_pos.mp pos
  obtain ⟨sw,inside⟩ := Finset.mem_filter.mp hs
  have out : v∉T := by
    intro hv
    have eq : insert v s=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset hv inside)
      (by rw [Finset.card_insert_of_notMem (data s sw).2.1,(data s sw).1,size]; omega)
    exact (data s sw).2.2 (eq ▸ present)
  exact absent ⟨T,size,present,out,parity⟩

/-- A present row away from v cannot be a singleton on the full missing
link whenever absent p-faces stop under one-vertex enlargements. -/
theorem present_row_has_mate {m p : ℕ} {X : Family m} {v : Fin m} {T r : Face m}
    (hp : 2≤p) (stop : Stopping (missing X p)) (dt : T.card=p) (present : T∈X)
    (away : v∉T) (hr : r∈missingLink X p v) (inside : r⊆T) :
    ∃ s ∈ missingLink X p v, s⊆T ∧ s≠r := by
  classical
  obtain ⟨dr,vr,miss⟩ := (Finset.mem_filter.mp hr).2
  have ns : ¬T⊆r := by
    intro h
    have := Finset.card_le_card h
    omega
  obtain ⟨j,jT,jr⟩ := Finset.not_subset.mp ns
  have jv : j≠v := fun eq => away (eq ▸ jT)
  have grown : insert j r=T := Finset.eq_of_subset_of_card_le (Finset.insert_subset jT inside)
    (by rw [Finset.card_insert_of_notMem jr,dr,dt]; omega)
  have old : insert v r∈missing X p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [Finset.card_insert_of_notMem vr,dr]; omega,miss⟩
  obtain ⟨q,hq,jq,incl⟩ := stop _ old j (by simpa using And.intro jv jr)
  rw [Finset.insert_comm,grown] at incl
  obtain ⟨dq,qout⟩ := (Finset.mem_filter.mp hq).2
  have vq : v∈q := by
    by_contra nmem
    have small : q⊆T := by
      intro x hx
      rcases Finset.mem_insert.mp (incl hx) with eq | h
      · exact False.elim (nmem (eq ▸ hx))
      · exact h
    have eq : q=T := Finset.eq_of_subset_of_card_le small (by rw [dq,dt])
    exact qout (eq ▸ present)
  refine ⟨q.erase v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [Finset.card_erase_of_mem vq,dq],Finset.notMem_erase _ _,by rwa [Finset.insert_erase vq]⟩,?_,?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp (incl (Finset.mem_of_mem_erase hx)) with eq | h
    · exact False.elim ((Finset.mem_erase.mp hx).1 eq)
    · exact h
  · intro eq
    exact jr (eq ▸ Finset.mem_erase.mpr ⟨jv,jq⟩)

/-- At least three missing p-faces meet every vertex of a nonempty stopped
layer above a complete (p−1)-layer, expressed by their distinct opposite faces. -/
theorem three_at_vertex {m p : ℕ} {X : Family m} (v : Fin m) (hp : 2≤p)
    (ac : Acyclic X) (lower : ∀ r : Face m, r.card=p-1 → r∈X)
    (stop : Stopping (missing X p)) (occ : (missing X p).Nonempty) :
    3≤(missingLink X p v).card := by
  classical
  obtain ⟨t,ht⟩ := occ
  have selected : ∃ q∈missing X p,v∈q := by
    by_cases vt : v∈t
    · exact ⟨t,ht,vt⟩
    · obtain ⟨q,hq,vq,_⟩ := stop t ht v vt
      exact ⟨q,hq,vq⟩
  obtain ⟨q,hq,vq⟩ := selected
  obtain ⟨dq,miss⟩ := (Finset.mem_filter.mp hq).2
  have link : (missingLink X p v).Nonempty := ⟨q.erase v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    by rw [Finset.card_erase_of_mem vq,dq],Finset.notMem_erase _ _,by rwa [Finset.insert_erase vq]⟩⟩
  obtain ⟨T,dt,present,away,odd⟩ := odd_present_row hp ac lower Finset.Subset.rfl link
  let S := (missingLink X p v).filter (· ⊆ T)
  change S.card%2=1 at odd
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  obtain ⟨mem,inside⟩ := Finset.mem_filter.mp hr
  obtain ⟨s,hs,small,diff⟩ := present_row_has_mate hp stop dt present away mem inside
  have two : 1<S.card := Finset.one_lt_card.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,small⟩,r,hr,diff⟩
  have bound : S.card≤(missingLink X p v).card := Finset.card_filter_le _ _
  omega

/-- A single absent (n−1)-face at the marked vertex forces at least m−n+1
missing n-faces there. All counted n-faces are on the original vertex set. -/
theorem marked_shadow {m n : ℕ} {Y : Family m} {q : Face m} {v : Fin m}
    (hn : 2≤n) (room : n≤ m) (complex : IsComplex Y) (dq : q.card=n-1)
    (vq : v∈q) (out : q∉Y) : m-n+1≤(missingLink Y n v).card := by
  classical
  let edges := qᶜ.image (fun j => insert j (q.erase v))
  have inj : Set.InjOn (fun j => insert j (q.erase v)) (↑qᶜ : Set (Fin m)) := by
    intro i hi j _ same
    change insert i (q.erase v)=insert j (q.erase v) at same
    have mem : i∈insert j (q.erase v) := by rw [←same]; exact Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp mem).elim id (fun h => False.elim ((Finset.mem_compl.mp hi) (Finset.mem_of_mem_erase h)))
  have count : edges.card=m-n+1 := by
    rw [show edges=qᶜ.image (fun j => insert j (q.erase v)) by rfl,Finset.card_image_of_injOn inj,
      Finset.card_compl,Fintype.card_fin,dq]
    omega
  have sub : edges⊆missingLink Y n v := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    have jq := Finset.mem_compl.mp hj
    have jv : j≠v := fun e => jq (e ▸ vq)
    have je : j∉q.erase v := fun h => jq (Finset.mem_of_mem_erase h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem je,Finset.card_erase_of_mem vq,dq]
      omega
    · intro hv
      exact (Finset.mem_insert.mp hv).elim (fun h => jv h.symm) (Finset.notMem_erase _ _)
    · rw [Finset.insert_comm,Finset.insert_erase vq]
      exact fun h => out (complex.2 _ h _ ⟨v,vq⟩ (Finset.subset_insert _ _))
  exact count ▸ Finset.card_le_card sub

/-- A lower bound at the marked vertex implies the registered extension when the previous-layer shadow exceeds the allowed input defect. -/
theorem registered_of_marked_cutoff {m n B : ℕ} {X : Family m} (v : Fin m) (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (vertices : ∀ j : Fin m,{j}∈X)
    (ha : Acyclic X) (few : (missingLink X n v).card≤B)
    (range : m≤n+3 ∨ B≤ m-n)
    (obstruction : ∀ Y : Family m,2≤n → Acyclic Y → (∀ r : Face m,r.card=n-1 → r∈Y) →
      Stopping (missing Y n) → (missing Y n).Nonempty → B<(missingLink Y n v).card) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s∈Y := by
  classical
  by_cases small : m≤n+3
  · exact small_codimension_extension small hn hX hd ha
  have local_bound := range.resolve_left small
  by_cases one : n=1
  · subst n
    exact dimension_one X hX hd vertices ha
  by_cases two : n=2
  · subst n
    exact dimension_two X hX hd vertices ha
  let F := Finset.univ.filter (fun Y : Family m => X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.Subset.rfl,hX,hd,ha⟩
  obtain ⟨Y,hy,best⟩ := Finset.exists_max_image F Finset.card ⟨X,start⟩
  obtain ⟨grow,hY,dy,ay⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (strict : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,grow.trans (Finset.ssubset_iff_subset_ne.mp strict).1,cz,dz,az⟩
    exact (not_le_of_gt (Finset.card_lt_card strict)) (best Z hz)
  have inc : missingLink Y n v⊆missingLink X n v := by
    intro r hr
    obtain ⟨dr,vr,out⟩ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dr,vr,fun h => out (grow h)⟩
  have cap := (Finset.card_le_card inc).trans few
  have lower (e : Face m) (de : e.card=n-1) : e∈Y := by
    by_contra outside
    have prior : Stopping (missing Y (n-1)) := by
      have stop := missing_stops (d:=n-2) hY dy ay (by omega) maximal
      rwa [show n-2+1=n-1 by omega] at stop
    have base : e∈missing Y (n-1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,outside⟩
    have lift : ∃ q∈missing Y (n-1),v∈q := by
      by_cases ve : v∈e
      · exact ⟨e,base,ve⟩
      · obtain ⟨q,hq,vq,_⟩ := prior _ base v ve
        exact ⟨q,hq,vq⟩
    obtain ⟨q,hq,vq⟩ := lift
    obtain ⟨dq,out⟩ := (Finset.mem_filter.mp hq).2
    have size := marked_shadow (by omega : 2≤n) (by omega : n≤ m) hY dq vq out
    omega
  refine ⟨Y,grow,hY,dy,ay,?_⟩
  intro e de
  by_contra outside
  have nonempty : (missing Y n).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,outside⟩⟩
  have last : Stopping (missing Y n) := by
    have stop := missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [show n-1+1=n by omega] at stop
  have size := obstruction Y (by omega) ay lower last nonempty
  omega

/-- The registered extension follows when any one original vertex belongs
to at most two missing n-element faces. -/
theorem registered_at_two_missing {m n : ℕ} {X : Family m} (v : Fin m) (hn : 0<n)
    (hX : IsComplex X) (hd : HasDim X n) (vertices : ∀ j : Fin m,{j}∈X)
    (ha : Acyclic X) (few : (missingLink X n v).card≤2) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=n → s∈Y := by
  apply registered_of_marked_cutoff v hn hX hd vertices ha few (by omega)
  intro _ hp ac lower stop occ
  exact three_at_vertex v hp ac lower stop occ

#print axioms W112.MarkedVertex.marked_shadow
#print axioms W112.MarkedVertex.registered_of_marked_cutoff
#print axioms W112.MarkedVertex.registered_at_two_missing

end W112.MarkedVertex
