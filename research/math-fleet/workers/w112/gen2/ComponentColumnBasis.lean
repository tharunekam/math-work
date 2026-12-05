import InitialColumnBasis

/-! Independent cones on different Johnson components of the original missing
layer. The chain reconstruction uses the registered signed simplicial boundary. -/
namespace W112.ComponentColumnBasis
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.InitialColumnBasis

variable {m p b : ℕ}

/-- All missing faces of the specified degree with other labels have become
available as zero columns for this coordinate projection. -/
def patch (X : Family m) (label : Face m → Fin b) (i : Fin b) (p : ℕ) : Family m :=
  X ∪ Finset.univ.filter (fun t => t.card=p+1 ∧ label t≠i)

def Separated (X : Family m) (label : Face m → Fin b) (p : ℕ) : Prop :=
  ∀ s t : Face m,s.card=p+1 → s∉X → t.card=p+1 → t∉X →
    (s∪t).card≤p+2 → label s=label t

private theorem outside_patch {X : Family m} {label : Face m → Fin b} {s : Face m}
    (sx : s∉X) : s∉patch X label (label s) p := by simp [patch,sx]

private theorem original_domain {X J : Family m} {label : Face m → Fin b} {i : Fin b} {v : Fin m}
    (hj : ∀ T∈J,T∈X ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉X) :
    ∀ T∈J,T∈patch X label i p ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉patch X label i p := by
  intro T h
  obtain ⟨old,off,size,fresh⟩ := hj T h
  refine ⟨Finset.mem_union_left _ old,off,size,?_⟩
  simp [patch,fresh,Finset.card_insert_of_notMem off,size]

private theorem facet_witness {X J : Family m} {label : Face m → Fin b} {i : Fin b} {v : Fin m}
    (owner : ∀ T∈J,∃ e : Face m,e.card=p+1 ∧ e∉X ∧ label e=i ∧ e⊆insert v T)
    {H : Face m} (h : H∈selected (patch X label i p) J v p) :
    ∃ e : Face m,e.card=p+1 ∧ e∉X ∧ label e=i ∧ e⊆H := by
  classical
  obtain ⟨size,hit,hm⟩ := (Finset.mem_filter.mp h).2
  rcases hm with out | old
  · have deg : (H.erase v).card=p+1 := by rw [Finset.card_erase_of_mem hit,size]; omega
    have outX : H.erase v∉X := fun yes => out (Finset.mem_union_left _ yes)
    have tag : label (H.erase v)=i := by
      by_contra other
      exact out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,deg,other⟩))
    exact ⟨H.erase v,deg,outX,tag,Finset.erase_subset _ _⟩
  · obtain ⟨e,grade,missing,tag,sub⟩ := owner _ old
    rw [Finset.insert_erase hit] at sub
    exact ⟨e,grade,missing,tag,sub⟩

private theorem facet_label {X J : Family m} {label : Face m → Fin b} {i : Fin b} {v : Fin m}
    (sep : Separated X label p)
    (owner : ∀ T∈J,∃ e : Face m,e.card=p+1 ∧ e∉X ∧ label e=i ∧ e⊆insert v T)
    {H s : Face m} (hit : H∈selected (patch X label i p) J v p)
    (deg : s.card=p+1) (missing : s∉X) (sub : s⊆H) : label s=i := by
  obtain ⟨e,ge,oe,ie,inc⟩ := facet_witness owner hit
  have hcard := (Finset.mem_filter.mp hit).2.1
  apply (sep s e deg missing ge oe _).trans ie
  exact (Finset.card_le_card (Finset.union_subset sub inc)).trans (le_of_eq hcard)

private theorem bd_pieces (c : Fin b → Face m → ℤ) (s : Face m) :
    bd (fun t => ∑ i,c i t) s=∑ i,bd (c i) s := by
  classical
  unfold bd
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The full original completion with independent marking vertices for the
initial components. Each selected old column has a nonzero marked incidence
somewhere in its own component, expressed by the explicit facet witness. -/
theorem registered_of_component_columns {X : Family m} (label : Face m → Fin b)
    (v : Fin b → Fin m) (J : Fin b → Family m)
    (hX : IsComplex X) (dimX : HasDim X (p+1)) (acX : Acyclic X)
    (sep : Separated X label p)
    (hj : ∀ i T,T∈J i → T∈X ∧ v i∉T ∧ T.card=p+1 ∧ insert (v i) T∉X)
    (owner : ∀ i T,T∈J i → ∃ e : Face m,e.card=p+1 ∧ e∉X ∧ label e=i ∧ e⊆insert (v i) T)
    (basis : ∀ i,ChartBasis (patch X label i p) (J i) (v i) p) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  classical
  let P (i : Fin b) := selected (patch X label i p) (J i) (v i) p
  let allTops : Family m := Finset.univ.biUnion P
  have inAll {i : Fin b} {H : Face m} (h : H∈P i) : H∈allTops :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have splitTop {H : Face m} (h : H∈allTops) : ∃ i,H∈P i := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact ⟨i,hi⟩
  have owns {i : Fin b} {s : Face m} {j : Fin m} (fresh : j∉s) (sx : s∉X)
      (hit : insert j s∈P i) : s.card=p+1 ∧ label s=i := by
    have size := (Finset.mem_filter.mp hit).2.1
    rw [Finset.card_insert_of_notMem fresh] at size
    have deg : s.card=p+1 := by omega
    exact ⟨deg,facet_label sep (owner i) hit deg sx (Finset.subset_insert _ _)⟩
  apply (W112.SelectFacets.extension_iff_selected_columns hX dimX acX).2
  refine ⟨allTops,?_,?_⟩
  · intro H hit
    obtain ⟨i,hi⟩ := splitTop hit
    refine ⟨(Finset.mem_filter.mp hi).2.1,?_⟩
    obtain ⟨e,deg,miss,_,sub⟩ := facet_witness (owner i) hi
    intro yes
    exact miss (hX.2 _ yes _ (Finset.card_pos.mp (by omega)) sub)
  · intro z gz closed
    have localFill (i : Fin b) := filling_at_mark (v i) (original_domain (hj i))
      (basis i) z gz closed
    choose c hc cover using localFill
    let u : Face m → ℤ := fun t => ∑ i,c i t
    have chain : IsChain allTops (p+1) u := by
      intro t nz
      obtain ⟨i,ne⟩ : ∃ i,c i t≠0 := by
        by_contra! zero
        exact nz (by simp [u,zero])
      exact ⟨inAll (hc i t ne).1,(hc i t ne).2⟩
    have filled (s : Face m) (sx : s∉X) : bd u s=z s := by
      change bd (fun t => ∑ i,c i t) s=z s
      rw [bd_pieces,Finset.sum_eq_single (label s)]
      · exact cover _ s (outside_patch sx)
      · intro i _ diff
        apply Finset.sum_eq_zero
        intro j hj'
        have fresh := (Finset.mem_sdiff.mp hj').2
        have empty : c i (insert j s)=0 := by
          by_contra ne
          exact diff (owns fresh sx (hc i _ ne).1).2.symm
        simp [empty]
      · simp
    refine ⟨u,⟨chain,filled⟩,?_⟩
    rintro w ⟨hw,hwfill⟩
    let d : Face m → ℤ := fun t => w t+(-1)*u t
    have hd : IsChain allTops (p+1) d := by
      intro t nz
      by_cases wz : w t=0
      · exact chain t (fun uz => nz (by simp [d,wz,uz]))
      · exact hw t wz
    have flat (s : Face m) (sx : s∉X) : bd d s=0 := by
      change bd (fun t => w t+(-1)*u t) s=0
      rw [bd_add_mul,hwfill s sx,filled s sx]
      ring
    have localZero (i : Fin b) : ∀ t,t∈P i → d t=0 := by
      let g : Face m → ℤ := fun t => if t∈P i then d t else 0
      have hg : IsChain (P i) (p+1) g := by
        intro t ne
        have hit : t∈P i := by by_contra out; exact ne (by simp [g,out])
        exact ⟨hit,(Finset.mem_filter.mp hit).2.1⟩
      have gf (s : Face m) (out : s∉patch X label i p) : bd g s=0 := by
        have sx : s∉X := fun yes => out (Finset.mem_union_left _ yes)
        rw [←flat s sx]
        apply Finset.sum_congr rfl
        intro j hj'
        have fresh := (Finset.mem_sdiff.mp hj').2
        by_cases nz : d (insert j s)=0
        · simp [g,nz]
        · obtain ⟨k,hk⟩ := splitTop (hd _ nz).1
          obtain ⟨deg,sk⟩ := owns fresh sx hk
          have same : label s=i := by
            by_contra diff
            exact out (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,deg,diff⟩))
          have ki : k=i := sk.symm.trans same
          have ihit : insert j s∈P i := ki ▸ hk
          simp only [g,if_pos ihit]
      intro t hit
      have val := injective_at_mark (v i) (basis i) hg gf t
      simpa [g,hit] using val
    funext t
    have zero : d t=0 := by
      by_contra nz
      obtain ⟨i,hit⟩ := splitTop (hd _ nz).1
      exact nz (localZero i t hit)
    change w t+(-1)*u t=0 at zero
    omega

#print axioms W112.ComponentColumnBasis.registered_of_component_columns

/-- Integral basis of the image of the actual present unmarked columns on
the originally missing marked coordinates in one Johnson component. -/
def LocalLatticeBasis (X J : Family m) (label : Face m → Fin b) (i : Fin b) (v : Fin m)
    (p : ℕ) : Prop :=
  (∀ c : Face m → ℤ,IsChain X p c → (∀ T,v∈T → c T=0) →
    ∃ d : Face m → ℤ,IsChain J p d ∧ ∀ r,v∉r → r.card=p →
      insert v r∉X → label (insert v r)=i → bd d r=bd c r) ∧
  (∀ d : Face m → ℤ,IsChain J p d → (∀ r,v∉r → r.card=p →
    insert v r∉X → label (insert v r)=i → bd d r=0) → ∀ T,d T=0)

private theorem coface_of_nonzero {c : Face m → ℤ} {r : Face m} (ne : bd c r≠0) :
    ∃ a : Fin m,a∉r ∧ c (insert a r)≠0 := by
  classical
  by_contra none
  apply ne
  apply Finset.sum_eq_zero
  intro a ha
  have off := (Finset.mem_sdiff.mp ha).2
  have zero : c (insert a r)=0 := by by_contra nz; exact none ⟨a,off,nz⟩
  rw [zero,mul_zero]

private theorem bd_off_grade {X : Family m} {d : Face m → ℤ} {r : Face m}
    (hd : IsChain X p d) (wrong : r.card≠p) : bd d r=0 := by
  by_contra ne
  obtain ⟨j,jr,nz⟩ := coface_of_nonzero ne
  have eq := (hd _ nz).2
  rw [Finset.card_insert_of_notMem jr] at eq
  omega

private theorem chart_of_local {X J : Family m} {label : Face m → Fin b} {i : Fin b}
    {v : Fin m} (sep : Separated X label p) (basis : LocalLatticeBasis X J label i v p) :
    ChartBasis (patch X label i p) J v p := by
  classical
  constructor
  · intro c hc offC
    let f : Face m → ℤ := fun T => if T∈X then c T else 0
    have hf : IsChain X p f := by
      intro T nz
      have yes : T∈X := by by_contra out; exact nz (by simp [f,out])
      exact ⟨yes,(hc T (fun zero => nz (by simp [f,yes,zero]))).2⟩
    have unmarked (T : Face m) (vt : v∈T) : f T=0 := by simp [f,offC T vt]
    obtain ⟨d,hd,hit⟩ := basis.1 f hf unmarked
    refine ⟨d,hd,?_⟩
    intro r off miss
    by_cases deg : r.card=p
    · let e := insert v r
      have size : e.card=p+1 := by simp [e,Finset.card_insert_of_notMem off,deg]
      have ex : e∉X := fun yes => miss (Finset.mem_union_left _ yes)
      have tag : label e=i := by
        by_contra diff
        exact miss (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,size,diff⟩))
      rw [hit r off deg ex tag]
      apply Finset.sum_congr rfl
      intro a _
      by_cases tx : insert a r∈X
      · simp [f,tx]
      · have empty : c (insert a r)=0 := by
          by_contra nz
          obtain ⟨hp,dt⟩ := hc _ nz
          have foreign : label (insert a r)≠i := by
            rcases Finset.mem_union.mp hp with original | other
            · exact (tx original).elim
            · exact (Finset.mem_filter.mp other).2.2
          apply foreign
          apply (sep (insert a r) e dt tx size ex _).trans tag
          have sub : insert a r∪e⊆insert a e := Finset.union_subset
            (Finset.insert_subset_insert _ (Finset.subset_insert _ _)) (Finset.subset_insert _ _)
          exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))
        simp [f,tx,empty]
    · rw [bd_off_grade hd deg,bd_off_grade hc deg]
  · intro d hd zero
    apply basis.2 d hd
    intro r off _ miss tag
    apply zero r off
    simp [patch,miss,tag]

private theorem original_witness {X J : Family m} {label : Face m → Fin b} {i : Fin b}
    {v : Fin m} (basis : LocalLatticeBasis X J label i v p)
    {T : Face m} (jt : T∈J) (size : T.card=p+1) :
    ∃ e : Face m,e.card=p+1 ∧ e∉X ∧ label e=i ∧ e⊆insert v T := by
  classical
  by_contra none
  let d : Face m → ℤ := fun t => if t=T then 1 else 0
  have hd : IsChain J p d := by
    intro t hit
    have eq : t=T := by by_contra ne; exact hit (by simp [d,ne])
    subst t
    exact ⟨jt,size⟩
  have closed (r : Face m) (off : v∉r) (rd : r.card=p) (out : insert v r∉X)
      (tag : label (insert v r)=i) : bd d r=0 := by
    by_contra nz
    obtain ⟨a,_,val⟩ := coface_of_nonzero nz
    have eq : insert a r=T := by by_contra ne; exact val (by simp [d,ne])
    have sub : r⊆T := eq ▸ Finset.subset_insert a r
    exact none ⟨insert v r,by rw [Finset.card_insert_of_notMem off,rd],out,tag,
      Finset.insert_subset_insert _ sub⟩
  have z := basis.2 d hd closed T
  simp [d] at z

/-- Independent actual column-lattice bases for all initial Johnson
components suffice for the full registered extension on the original board. -/
theorem registered_of_component_lattice_bases {X : Family m} (label : Face m → Fin b)
    (v : Fin b → Fin m) (J : Fin b → Family m)
    (hX : IsComplex X) (dimX : HasDim X (p+1)) (acX : Acyclic X)
    (sep : Separated X label p) (hj : ∀ i T,T∈J i → T∈X ∧ v i∉T ∧ T.card=p+1)
    (basis : ∀ i,LocalLatticeBasis X (J i) label i (v i) p) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  have own (i : Fin b) (T : Face m) (jT : T∈J i) := original_witness (basis i) jT (hj i T jT).2.2
  apply registered_of_component_columns label v J hX dimX acX sep _ own (fun i => chart_of_local sep (basis i))
  intro i T jT
  obtain ⟨old,off,size⟩ := hj i T jT
  refine ⟨old,off,size,?_⟩
  obtain ⟨e,deg,miss,_,sub⟩ := own i T jT
  exact fun yes => miss (hX.2 _ yes _ (Finset.card_pos.mp (by omega)) sub)

#print axioms W112.ComponentColumnBasis.registered_of_component_lattice_bases

end W112.ComponentColumnBasis
