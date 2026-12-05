import StoppingComponents

/-! A nonempty stopping subfamily of missing ridges with a common codimension-two
face would contain a graph cut. Such a cut contradicts the actual integral
chain filling in a complex with a complete lower layer. -/
namespace W112.GraphCore
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.SecondWeight W112.StoppingFamilies

/-- A binary lower cochain detecting one physical ridge must also detect an
old ridge, by filling the boundary of that ridge with the integral old chains. -/
theorem detect_old_ridge {m p : ℕ} {X : Family m} (hp : 2 ≤ p) (ac : Acyclic X)
    (lower : ∀ s : Face m, s.card=p-1 → s∈X) (z : Face m → ZMod 2)
    {e : Face m} (de : e.card=p) (detect : (∑ v∈e,z (e.erase v))≠0) :
    ∃ s∈X, s.card=p ∧ (∑ v∈s,z (s.erase v))≠0 := by
  classical
  by_contra none
  let b : Face m → ℤ := fun s => if e=s then 1 else 0
  have chain : IsChain X (p-2) (bd b) := by
    intro t ht
    have dt := (bd_unit_support ht).2
    exact ⟨lower t (by omega),by omega⟩
  obtain ⟨d,hd,fill⟩ := ac (p-2) (bd b) chain (bd_bd b)
  have pair : (∑ t : Face m,z t*(bd d t : ZMod 2)) =
      ∑ t : Face m,z t*(bd b t : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [fill]
  rw [pair_boundary, pair_boundary] at pair
  have left : (∑ s : Face m,(∑ v∈s,z (s.erase v))*(d s : ZMod 2))=0 := by
    apply Finset.sum_eq_zero
    intro s _
    by_cases nz : d s=0
    · simp [nz]
    · obtain ⟨hs,ds⟩ := hd s nz
      have zero : (∑ v∈s,z (s.erase v))=0 := by
        by_contra ne
        exact none ⟨s,hs,by omega,ne⟩
      simp [zero]
  have right : (∑ s : Face m,(∑ v∈s,z (s.erase v))*(b s : ZMod 2)) = ∑v∈e,z (e.erase v) := by
    rw [Finset.sum_eq_single e]
    · simp [b]
    · intro s _ ne
      simp [b,ne.symm]
    · simp
  rw [left,right] at pair
  exact detect pair.symm

private theorem two_vertices {m p : ℕ} {F s : Face m} (df : F.card+2=p)
    (ds : s.card=p) (fs : F⊆s) :
    ∃ u v : Fin m, u≠v ∧ u∉F ∧ v∉F ∧ s=insert u (insert v F) := by
  classical
  have two : (s \ F).card=2 := by rw [Finset.card_sdiff_of_subset fs,ds];omega
  obtain ⟨u,v,uv,eq⟩ := Finset.card_eq_two.mp two
  have hu : u∈s \ F := eq ▸ Finset.mem_insert_self _ _
  have hv : v∈s \ F := by rw [eq];simp
  obtain ⟨us,uf⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨vs,vf⟩ := Finset.mem_sdiff.mp hv
  refine ⟨u,v,uv,uf,vf,Finset.Subset.antisymm ?_ (Finset.insert_subset us (Finset.insert_subset vs fs))⟩
  intro y hy
  by_cases yf : y∈F
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem yf)
  · have h := Finset.mem_sdiff.mpr ⟨hy,yf⟩
    rw [eq] at h
    rcases Finset.mem_insert.mp h with hu | hv
    · exact Finset.mem_insert.mpr (Or.inl hu)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hv)))

private noncomputable def cutCochain {m : ℕ} (F P : Face m) (t : Face m) : ZMod 2 :=
  if t∈P.image (fun v => insert v F) then 1 else 0

private theorem cut_value {m : ℕ} (F P : Face m) {v : Fin m} (vf : v∉F) :
    cutCochain F P (insert v F)=(if v∈P then 1 else 0) := by
  classical
  have yes : insert v F∈P.image (fun u => insert u F) ↔ v∈P := by
    constructor
    · intro h
      obtain ⟨u,up,eq⟩ := Finset.mem_image.mp h
      have vu : v∈insert u F := eq.symm ▸ Finset.mem_insert_self v F
      exact (Finset.mem_insert.mp vu).resolve_right vf ▸ up
    · intro vp
      exact Finset.mem_image.mpr ⟨v,vp,rfl⟩
  simp only [cutCochain,yes]

private theorem cut_edge {m : ℕ} (F P : Face m) {u v : Fin m}
    (uf : u∉F) (vf : v∉F) (uv : u≠v) :
    (∑ x∈insert u (insert v F),cutCochain F P ((insert u (insert v F)).erase x)) =
      (if v∈P then 1 else 0)+(if u∈P then 1 else 0) := by
  classical
  have uf' : u∉insert v F := by simp [uv,uf]
  have vf' : v∉insert u F := by simp [uv.symm,vf]
  have ev : (insert u (insert v F)).erase v=insert u F := by
    rw [Finset.insert_comm,Finset.erase_insert vf']
  have zero : (∑ x∈F,cutCochain F P ((insert u (insert v F)).erase x))=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have no : (insert u (insert v F)).erase x ∉ P.image (fun i => insert i F) := by
      intro h
      obtain ⟨i,_,ei⟩ := Finset.mem_image.mp h
      exact (Finset.notMem_erase x _) (ei ▸ Finset.mem_insert_of_mem (b:=i) hx)
    simp [cutCochain,no]
  rw [Finset.sum_insert uf',Finset.sum_insert vf,Finset.erase_insert uf',ev,zero,
    add_zero,cut_value F P vf,cut_value F P uf]

private theorem detects_core {m : ℕ} (F P s : Face m)
    (detect : (∑x∈s,cutCochain F P (s.erase x))≠0) : F⊆s := by
  classical
  by_contra ns
  apply detect
  apply Finset.sum_eq_zero
  intro x _
  have no : s.erase x∉P.image (fun i => insert i F) := by
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact ns ((Finset.subset_insert i F).trans (eq ▸ Finset.erase_subset x s))
  simp [cutCochain,no]


/-- There is no nonempty stopping family of missing p-ridges with a common
(p-2)-face, even if it spans every vertex and has arbitrarily many members.
The complement of its link graph is a union of cliques, yielding an excluded cut. -/
theorem no_rank_two_core {m p : ℕ} {X C : Family m} {F : Face m}
    (hp : 2 ≤ p) (ac : Acyclic X) (lower : ∀ s : Face m, s.card=p-1 → s∈X)
    (sub : C ⊆ missing X p) (stop : Stopping C) (ne : C.Nonempty)
    (df : F.card+2=p) (common : ∀ s∈C, F⊆s) : False := by
  classical
  have degrees (s : Face m) (hs : s∈C) : s.card=p := (Finset.mem_filter.mp (sub hs)).2.1
  have edgeSize (u v : Fin m) (uf : u∉F) (vf : v∉F) (uv : u≠v) :
      (insert u (insert v F)).card=p := by
    rw [Finset.card_insert_of_notMem (by simp [uf,uv]),Finset.card_insert_of_notMem vf]
    omega
  obtain ⟨e,he⟩ := ne
  obtain ⟨a,b,ab,af,bf,shape⟩ := two_vertices df (degrees e he) (common e he)
  have marked : insert a (insert b F)∈C := shape ▸ he
  let P := Finset.univ.filter (fun i : Fin m => insert a (insert i F)∉C)
  have ap : a∈P := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro h
    have ds := degrees _ h
    simp only [Finset.insert_idem,Finset.card_insert_of_notMem af] at ds
    omega
  have bp : b∉P := fun h => (Finset.mem_filter.mp h).2 marked
  have detects : (∑v∈e,cutCochain F P (e.erase v))≠0 := by
    rw [shape,cut_edge F P af bf ab]
    simp [ap,bp]
  have cross (i j : Fin m) (ifree : i∉F) (jfree : j∉F) (ip : i∈P) (jp : j∉P) :
      insert i (insert j F)∈C := by
    have ij : i≠j := fun eq => jp (eq ▸ ip)
    have aj : insert a (insert j F)∈C := by
      by_contra out
      exact jp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,out⟩)
    by_cases ia : i=a
    · simpa only [ia] using aj
    have free : i∉insert a (insert j F) := by simp [ia,ij,ifree]
    obtain ⟨q,hq,iq,qs⟩ := stop _ aj i free
    have fq := common q hq
    by_cases jq : j∈q
    · have eq := Finset.eq_of_subset_of_card_le
          (Finset.insert_subset iq (Finset.insert_subset jq fq))
          (by rw [edgeSize i j ifree jfree ij,degrees q hq])
      exact eq ▸ hq
    · have includeQ : q⊆insert a (insert i F) := by
        intro v hv
        rcases Finset.mem_insert.mp (qs hv) with vi | rest
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl vi))
        rcases Finset.mem_insert.mp rest with va | rest
        · exact Finset.mem_insert.mpr (Or.inl va)
        rcases Finset.mem_insert.mp rest with vj | fin
        · exact False.elim (jq (vj ▸ hv))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem fin)
      have eq := Finset.eq_of_subset_of_card_le includeQ
        (by rw [edgeSize a i af ifree (Ne.symm ia),degrees q hq])
      exact False.elim ((Finset.mem_filter.mp ip).2 (eq ▸ hq))
  obtain ⟨s,old,ds,hit⟩ := detect_old_ridge hp ac lower (cutCochain F P) (degrees e he) detects
  obtain ⟨u,v,uv,uf,vf,form⟩ := two_vertices df ds (detects_core F P s hit)
  rw [form,cut_edge F P uf vf uv] at hit
  have equalOnes : (1 : ZMod 2)+1=0 := by decide
  have markedOld : s∈C := by
    rw [form]
    by_cases up : u∈P
    · by_cases vp : v∈P
      · simp [up,vp,equalOnes] at hit
      · exact cross u v uf vf up vp
    · by_cases vp : v∈P
      · rw [Finset.insert_comm]
        exact cross v u vf uf vp up
      · simp [up,vp] at hit
  exact (Finset.mem_filter.mp (sub markedOld)).2.2 old


/-- An arbitrary number of arbitrarily large deficient components can be filled
if each initially shares a codimension-two core. The core can vary by component. -/
theorem extend_of_graph_components {m n : ℕ} {X : Family m} (hn : 2 ≤ n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (lower : ∀ s : Face m, s.card=n-1 → s∈X)
    (blocks : ∀ e∈missing X n, ∃ C : Family m, e∈C ∧
      W112.StoppingComponents.Isolated C X n ∧ ∃ F : Face m, F.card+2=n ∧ ∀ s∈C, F⊆s) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ e : Face m, e.card=n → e∈Y := by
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
  have current : e∈missing Y n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,de,miss⟩
  have inc : missing Y n ⊆ missing X n := by
    intro t ht
    obtain ⟨dt,out⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,dt,fun h => out (grow h)⟩
  obtain ⟨C,ec,closed,Fcore,dcore,core⟩ := blocks e (inc current)
  let D := C ∩ missing Y n
  have keep : W112.StoppingComponents.Isolated D Y n := by
    refine ⟨Finset.inter_subset_right,?_⟩
    intro f hf q hq near
    exact Finset.mem_inter.mpr ⟨closed.2 f (Finset.mem_inter.mp hf).1 q (inc hq) near,hq⟩
  have shift : n-1+1=n := by omega
  have allstop : Stopping (missing Y n) := by
    have result := W112.StoppingFamilies.missing_stops (d:=n-1) hY dy ay (by omega) maximal
    rwa [shift] at result
  have stop : Stopping D := by
    intro t ht j off
    obtain ⟨q,hq,jq,sub⟩ := allstop t (keep.1 ht) j off
    have cap := Finset.card_le_card (Finset.union_subset (Finset.subset_insert j t) sub)
    rw [Finset.card_insert_of_notMem off,(Finset.mem_filter.mp (keep.1 ht)).2.1] at cap
    exact ⟨q,keep.2 t ht q hq cap,jq,sub⟩
  have ne : D.Nonempty := ⟨e,Finset.mem_inter.mpr ⟨ec,current⟩⟩
  have complete (s : Face m) (ds : s.card=n-1) := grow (lower s ds)
  exact no_rank_two_core hn ay complete keep.1 stop ne dcore
    (fun s hs => core s (Finset.mem_inter.mp hs).1)

end W112.GraphCore
