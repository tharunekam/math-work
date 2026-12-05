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

/-- Old chamber coordinates whose cone is a genuinely new top simplex. -/
def available (X : Family m) (v : Fin m) (p : ℕ) : Family m :=
  X.filter (fun T => v∉T ∧ T.card=p+1 ∧ insert v T∉X)

/-- The physical complementary row selection. Its source consists solely of
the old top facets which avoid the marking vertex. -/
def TopCoordinates (X W : Family m) (v : Fin m) (p : ℕ) : Prop :=
  ∀ f : Face m → ℤ,∃! d : Face m → ℤ,
    (IsChain X (p+1) d ∧ (∀ H,v∈H → d H=0)) ∧ ∀ T∈W,bd d T=f T

/-- Selecting integral coordinates for boundaries of the old top chains in
the deletion finishes the registered extension, in arbitrary degrees and rank.
The complementary chamber labels are the actual basis of the initial chart. -/
theorem registered_of_top_coordinates {X W : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X) (sub : W⊆available X v p)
    (coords : TopCoordinates X W v p) :
    ∃ Y : Family m,X⊆Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m,s.card=p+1 → s∈Y := by
  classical
  let A := available X v p
  let J := A\W
  have active (T : Face m) (mem : T∈A) : T∈X ∧ v∉T ∧ T.card=p+1 ∧ insert v T∉X :=
    Finset.mem_filter.mp mem
  have domain (T : Face m) (mem : T∈J) := active T (Finset.mem_sdiff.mp mem).1
  apply registered_of_initial_columns v hX dimX ac domain
  constructor
  · intro c hc markC
    obtain ⟨d,⟨⟨hd,markD⟩,fill⟩,_⟩ := coords c
    let g : Face m → ℤ := fun t => c t+(-1)*bd d t
    let f : Face m → ℤ := fun t => if insert v t∈X then 0 else g t
    have hg : IsChain X p g := by
      intro t ne
      by_cases zero : c t=0
      · exact boundary_is_chain hX hd t (fun z => ne (by simp [g,zero,z]))
      · exact hc _ zero
    have old (T : Face m) (mark : v∈T) : g T=0 := by
      have zz : bd d T=0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [markD _ (Finset.mem_insert_of_mem mark),mul_zero]
      simp [g,markC _ mark,zz]
    have hf : IsChain J p f := by
      intro t nz
      have fresh : insert v t∉X := by intro yes; exact nz (by simp [f,yes])
      have ng : g t≠0 := fun zero => nz (by simp [f,zero])
      have off : v∉t := fun mark => ng (old _ mark)
      have hit := hg _ ng
      have aw : t∉W := by intro wt; exact ng (by simp [g,fill _ wt])
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hit.1,off,hit.2,fresh⟩,aw⟩,hit.2⟩
    refine ⟨f,hf,?_⟩
    intro r _ out
    have equal : bd f r=bd g r := by
      apply Finset.sum_congr rfl
      intro j _
      have absent : insert v (insert j r)∉X := fun yes => out (hX.2 _ yes _
        (Finset.insert_nonempty _ _) (Finset.insert_subset_insert _ (Finset.subset_insert j r)))
      simp [f,absent]
    rw [equal]
    change bd (fun t => c t+(-1)*bd d t) r=bd c r
    rw [bd_add_mul,bd_bd]
    ring
  · intro c hc zero
    have old : IsChain X p c := fun t ne => ⟨(domain _ (hc t ne).1).1,(hc t ne).2⟩
    have markC (T : Face m) (mark : v∈T) : c T=0 := by
      by_contra ne
      exact (domain _ (hc T ne).1).2.1 mark
    obtain ⟨d,hd,fill⟩ := (old_kernel_iff v hX ac old markC).1 zero
    let e : Face m → ℤ := fun s => if v∈s then 0 else d s
    have he : IsChain X (p+1) e := fun t ne => hd t (fun z => ne (by simp [e,z]))
    have marked (s : Face m) (hit : v∈s) : e s=0 := by simp [e,hit]
    have agree (t : Face m) (ta : t∈A) : bd e t=c t := by
      obtain ⟨_,off,_,missing⟩ := active _ ta
      rw [←fill t off]
      apply Finset.sum_congr rfl
      intro j _
      by_cases jv : j=v
      · subst j
        have empty : d (insert v t)=0 := by by_contra ne; exact missing (hd _ ne).1
        simp [e,empty]
      · have vt : v∉insert j t := fun hit => (Finset.mem_insert.mp hit).elim (Ne.symm jv) off
        simp [e,vt]
    obtain ⟨u,_,unique⟩ := coords (fun _ => 0)
    have eu : e=u := unique e ⟨⟨he,marked⟩,fun t wt => by
      rw [agree t (sub wt)]
      by_contra ne
      exact (Finset.mem_sdiff.mp (hc t ne).1).2 wt⟩
    have zu : (fun _ : Face m => (0:ℤ))=u := unique _ ⟨⟨fun _ ne => (ne rfl).elim,fun _ _ => rfl⟩,
      fun _ _ => by simp [bd]⟩
    have no : e=(fun _ => 0) := eu.trans zu.symm
    intro t
    by_contra ne
    have eq := agree t (Finset.mem_sdiff.mp (hc t ne).1).1
    rw [no] at eq
    simp [bd] at eq
    exact ne eq.symm

#print axioms W112.InitialTopRelations.registered_of_top_coordinates

/-- An old top chain is determined by its boundary coordinates at the
available old ridges. This is integral injectivity of the physical deletion
boundary on the original top facets, including all initial lower holes. -/
theorem top_injective {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X) {d : Face m → ℤ}
    (hd : IsChain X (p+1) d) (old : ∀ H,v∈H → d H=0)
    (zero : ∀ T∈available X v p,bd d T=0) : ∀ H,d H=0 := by
  classical
  let f := cone v (bd d)
  have hf : IsChain X (p+1) f := by
    intro H ne
    have mark : v∈H := by by_contra off; exact ne (by simp [f,cone,off])
    have hit : bd d (H.erase v)≠0 := fun z => ne (by simp [f,cone,mark,z])
    obtain ⟨face,size⟩ := boundary_is_chain hX hd _ hit
    have mem : H∈X := by
      by_contra out
      apply hit
      apply zero
      exact Finset.mem_filter.mpr ⟨face,Finset.notMem_erase _ _,size,by rwa [Finset.insert_erase mark]⟩
    rw [Finset.card_erase_of_mem mark] at size
    have pos := Finset.card_pos.mpr (Finset.nonempty_of_mem mark)
    exact ⟨mem,by omega⟩
  let z : Face m → ℤ := fun t => d t+(-1)*f t
  have hz : IsChain X (p+1) z := by
    intro t ne
    by_cases empty : d t=0
    · exact hf t (fun nil => ne (by simp [z,empty,nil]))
    · exact hd t empty
  have cycle (t : Face m) : bd z t=0 := by
    change bd (fun s => d s+(-1)*cone v (bd d) s) t=0
    rw [bd_add_mul,cone_boundary_of_cycle v (bd d) (bd_bd d)]
    ring
  obtain ⟨w,hw,fill⟩ := ac (p+1) z hz cycle
  have empty (s : Face m) : w s=0 := by
    by_contra ne
    obtain ⟨mem,size⟩ := hw s ne
    have cap := dimX.2 s mem
    omega
  intro H
  by_cases mark : v∈H
  · exact old _ mark
  · have same := fill H
    simpa [bd,empty,z,f,cone,mark] using same.symm

/-- The image of the literal old top-boundary restriction is primitive.
A coordinatewise integral quotient on the available ridges is the boundary of
an old top chain; no division is taken on a missing face or a link cell. -/
theorem top_saturated {X : Family m} (v : Fin m) (hX : IsComplex X) (ac : Acyclic X)
    {d : Face m → ℤ} (hd : IsChain X (p+1) d) (off : ∀ H,v∈H → d H=0)
    (k : ℤ) (nonzero : k≠0) (a : Face m → ℤ)
    (divides : ∀ T∈available X v p,k*a T=bd d T) :
    ∃ w : Face m → ℤ,(IsChain X (p+1) w ∧ (∀ H,v∈H → w H=0)) ∧
      ∀ T∈available X v p,bd w T=a T := by
  classical
  let A := available X v p
  let c : Face m → ℤ := fun t => if t∈A then a t else 0
  have source : IsChain X p c := by
    intro t nz
    have at' : t∈A := by by_contra no; exact nz (by simp [c,no])
    obtain ⟨mem,_,sz,_⟩ := Finset.mem_filter.mp at'
    exact ⟨mem,sz⟩
  have co (t : Face m) (vt : v∈t) : c t=0 := by
    have out : t∉A := fun hit => (Finset.mem_filter.mp hit).2.1 vt
    simp [c,out]
  have kernel (r : Face m) (_vr : v∉r) (missing : insert v r∉X) : bd c r=0 := by
    have scaled : k*bd c r=bd (bd d) r := by
      unfold bd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have eq : k*c (insert j r)=bd d (insert j r) := by
        by_cases hit : insert j r∈A
        · simpa [c,hit] using divides _ hit
        · have zero : bd d (insert j r)=0 := by
            by_contra nz
            obtain ⟨mem,size⟩ := boundary_is_chain hX hd _ nz
            have noApex : v∉insert j r := by
              intro vt
              obtain ⟨q,_,val⟩ := supported_coface nz
              exact val (off _ (Finset.mem_insert_of_mem vt))
            have absent : insert v (insert j r)∉X := fun yes => missing (hX.2 _ yes _
              (Finset.insert_nonempty _ _) (Finset.insert_subset_insert _ (Finset.subset_insert j r)))
            exact hit (Finset.mem_filter.mpr ⟨mem,noApex,size,absent⟩)
          simp [c,hit,zero]
      calc
        k*(sgn (insert j r) j*c (insert j r)) = sgn (insert j r) j*(k*c (insert j r)) := by ring
        _ = _ := by rw [eq]
    rw [bd_bd] at scaled
    exact (mul_eq_zero.mp scaled).resolve_left nonzero
  obtain ⟨w,hw,fill⟩ := (old_kernel_iff v hX ac source co).1 kernel
  let u : Face m → ℤ := fun s => if v∈s then 0 else w s
  have hu : IsChain X (p+1) u := fun t ne => hw t (fun z => ne (by simp [u,z]))
  refine ⟨u,⟨hu,fun H h => by simp [u,h]⟩,?_⟩
  intro t ht
  obtain ⟨_,vt,_,fresh⟩ := Finset.mem_filter.mp ht
  have agree : bd u t=bd w t := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases eq : j=v
    · subst j
      have nil : w (insert v t)=0 := by by_contra ne; exact fresh (hw _ ne).1
      simp [u,nil]
    · have outside : v∉insert j t := fun yes => (Finset.mem_insert.mp yes).elim (Ne.symm eq) vt
      simp [u,outside]
  simpa [c,ht] using agree.trans (fill _ vt)

#print axioms W112.InitialTopRelations.top_injective
#print axioms W112.InitialTopRelations.top_saturated

/-- Every common divisor of the available boundary coordinates already
divides every original top coefficient. In particular support independence
over every prime follows on the literal original deletion chart. -/
theorem top_coordinate_divisibility {X : Family m} (v : Fin m) (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X) {d : Face m → ℤ}
    (hd : IsChain X (p+1) d) (old : ∀ H,v∈H → d H=0) (k : ℤ) (nz : k≠0) :
    (∀ T∈available X v p,k∣bd d T) ↔ ∀ H,k∣d H := by
  classical
  constructor
  · intro divides
    have values (t : Face m) : ∃ q : ℤ,t∈available X v p → k*q=bd d t := by
      by_cases hit : t∈available X v p
      · obtain ⟨q,hq⟩ := divides t hit
        exact ⟨q,fun _ => hq.symm⟩
      · exact ⟨0,fun h => (hit h).elim⟩
    choose a ha using values
    obtain ⟨w,⟨hw,off⟩,fill⟩ := top_saturated v hX ac hd old k nz a ha
    let e : Face m → ℤ := fun t => d t+(-k)*w t
    have he : IsChain X (p+1) e := by
      intro t ne
      by_cases empty : d t=0
      · exact hw t (fun no => ne (by simp [e,empty,no]))
      · exact hd t empty
    have eo (t : Face m) (mark : v∈t) : e t=0 := by simp [e,old _ mark,off _ mark]
    have allZero (t : Face m) (hit : t∈available X v p) : bd e t=0 := by
      change bd (fun s => d s+(-k)*w s) t=0
      rw [bd_add_mul,fill t hit,←ha t hit]
      ring
    intro H
    refine ⟨w H,?_⟩
    have q := top_injective v hX dimX ac he eo allZero H
    change d H+(-k)*w H=0 at q
    linear_combination q
  · intro divides t _
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right (divides _) _

#print axioms W112.InitialTopRelations.top_coordinate_divisibility

end W112.InitialTopRelations
