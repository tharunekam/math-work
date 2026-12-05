import SelectFacets

/-! Physical block decomposition of the exact integral selector, without a
completeness hypothesis on the starting lower skeleton. -/
namespace W112.ComponentBasis
open OMA.S_mo_364725 W112.RelativeChains W112.SelectFacets
abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

variable {m p : ℕ} {ι : Type*} [DecidableEq ι]

def block (J : Family m) (col : Face m → ι) (i : ι) : Family m :=
  J.filter (fun t => col t=i)

def BlockBasis (X J : Family m) (p : ℕ) (row : Face m → ι) (i : ι) : Prop :=
  ∀ z : Face m → ℤ, Grade (p+1) z → (∀ s, bd z s=0) →
    ∃! u : Face m → ℤ, IsChain J (p+1) u ∧ ∀ s, s∉X → row s=i → bd u s=z s

def Physical (X J : Family m) (p : ℕ) (row col : Face m → ι) : Prop :=
  ∀ t∈J, ∀ s : Face m, s∉X → s.card=p+1 → s⊆t → row s=col t

private def piece (col : Face m → ι) (i : ι) (u : Face m → ℤ) (t : Face m) : ℤ :=
  if col t=i then u t else 0

private def glue (col : Face m → ι) (v : ι → Face m → ℤ) (t : Face m) : ℤ := v (col t) t

private theorem piece_chain {J : Family m} {col : Face m → ι} (i : ι)
    {u : Face m → ℤ} (chain : IsChain J (p+1) u) :
    IsChain (block J col i) (p+1) (piece col i u) := by
  intro t nonzero
  by_cases eq : col t=i
  · have value : u t≠0 := by simpa only [piece,if_pos eq] using nonzero
    obtain ⟨member,size⟩ := chain t value
    exact ⟨Finset.mem_filter.mpr ⟨member,eq⟩,size⟩
  · simp [piece,eq] at nonzero

private theorem piece_boundary {X J : Family m} {row col : Face m → ι}
    (physical : Physical X J p row col) (i : ι) {u : Face m → ℤ}
    (chain : IsChain J (p+1) u) (s : Face m) (off : s∉X) (label : row s=i) :
    bd (piece col i u) s=bd u s := by
  classical
  unfold bd
  apply Finset.sum_congr rfl
  intro v hv
  by_cases zero : u (insert v s)=0
  · simp [piece,zero]
  · obtain ⟨member,size⟩ := chain _ zero
    have absent := (Finset.mem_sdiff.mp hv).2
    rw [Finset.card_insert_of_notMem absent] at size
    have same := physical _ member s off (by omega) (Finset.subset_insert _ _)
    rw [piece,if_pos (same.symm.trans label)]

private theorem glue_chain {J : Family m} {col : Face m → ι}
    {v : ι → Face m → ℤ} (chains : ∀ i, IsChain (block J col i) (p+1) (v i)) :
    IsChain J (p+1) (glue col v) := by
  intro t nz
  obtain ⟨mem,size⟩ := chains (col t) t nz
  exact ⟨(Finset.mem_filter.mp mem).1,size⟩

private theorem glue_boundary {X J : Family m} {row col : Face m → ι}
    (physical : Physical X J p row col) {v : ι → Face m → ℤ}
    (chains : ∀ i, IsChain (block J col i) (p+1) (v i))
    (s : Face m) (off : s∉X) : bd (glue col v) s = bd (v (row s)) s := by
  classical
  unfold bd
  apply Finset.sum_congr rfl
  intro x hx
  let t := insert x s
  have absent := (Finset.mem_sdiff.mp hx).2
  change _ * v (col t) t = _ * v (row s) t
  by_cases eq : col t=row s
  · rw [eq]
  · have left : v (col t) t=0 := by
      by_contra nz
      obtain ⟨member,size⟩ := chains (col t) t nz
      change (insert x s).card=_ at size
      rw [Finset.card_insert_of_notMem absent] at size
      exact eq (physical _ (Finset.mem_filter.mp member).1 s off (by omega) (Finset.subset_insert _ _)).symm
    have right : v (row s) t=0 := by
      by_contra nz
      exact eq (Finset.mem_filter.mp ((chains (row s) t nz).1)).2
    rw [left,right]

/-- Global unique integral coefficients are equivalent to unique integral
coefficients within each physical block, for every ambient cycle. -/
theorem basis_iff_blocks {X J : Family m} {row col : Face m → ι}
    (physical : Physical X J p row col) :
    BasisOnNew X J p ↔ ∀ i, BlockBasis X (block J col i) p row i := by
  classical
  constructor
  · intro all_ i z grade cycle
    obtain ⟨u,⟨chain,values⟩,unique⟩ := all_ z grade cycle
    refine ⟨piece col i u,⟨piece_chain i chain,fun s off label =>
      (piece_boundary physical i chain s off label).trans (values s off)⟩,?_⟩
    intro alt halt
    let v (j : ι) := if j=i then alt else piece col j u
    have chains (j : ι) : IsChain (block J col j) (p+1) (v j) := by
      by_cases eq : j=i
      · subst j
        simpa only [v,if_pos rfl] using halt.1
      · simpa only [v,if_neg eq] using piece_chain j chain
    have match_ (s : Face m) (off : s∉X) : bd (glue col v) s=z s := by
      rw [glue_boundary physical chains s off]
      by_cases eq : row s=i
      · simpa only [v,if_pos eq] using halt.2 s off eq
      · simpa only [v,if_neg eq] using
          (piece_boundary physical (row s) chain s off rfl).trans (values s off)
    have eq := unique (glue col v) ⟨glue_chain chains,match_⟩
    funext t
    by_cases label : col t=i
    · simpa only [glue,v,label,if_pos rfl,piece] using congrFun eq t
    · have zero : alt t=0 := by
        by_contra nz
        exact label (Finset.mem_filter.mp ((halt.1 t nz).1)).2
      simp [piece,label,zero]
  · intro each z grade cycle
    choose v spec unique using fun i => each i z grade cycle
    have chains (i : ι) := (spec i).1
    refine ⟨glue col v,⟨glue_chain chains,fun s off =>
      (glue_boundary physical chains s off).trans ((spec (row s)).2 s off rfl)⟩,?_⟩
    rintro other ⟨old,values⟩
    funext t
    have local_ := unique (col t) (piece col (col t) other)
      ⟨piece_chain _ old,fun s off label =>
        (piece_boundary physical _ old s off label).trans (values s off)⟩
    simpa only [glue,piece,if_pos rfl] using congrFun local_ t

def Coherent (X : Family m) (p : ℕ) (row : Face m → ι) : Prop :=
  ∀ r s : Face m, r∉X → s∉X → r.card=p+1 → s.card=p+1 →
    (r ∪ s).card≤p+2 → row r=row s

noncomputable def column (X : Family m) (p : ℕ) (row : Face m → ι)
    (t : Face m) : ι := by
  classical
  exact if h : ∃ r : Face m, r∉X ∧ r.card=p+1 ∧ r⊆t then row h.choose else row ∅

private theorem physical_column {X J : Family m} {row : Face m → ι}
    (coherent : Coherent X p row) (grades : ∀ t∈J, t.card=p+2) :
    Physical X J p row (column X p row) := by
  classical
  intro t ht s off ds st
  have witness : ∃ r : Face m, r∉X ∧ r.card=p+1 ∧ r⊆t := ⟨s,off,ds,st⟩
  rw [column,dif_pos witness]
  obtain ⟨out,size,inner⟩ := witness.choose_spec
  exact coherent s witness.choose off out ds size
    ((Finset.card_le_card (Finset.union_subset st inner)).trans (grades t ht).le)

/-- The complete original-skeleton extension is equivalent to independent
selection of actual new top simplices on each group of adjacent absent ridges.
The local specifications test the same globally realizable cycles. -/
theorem extension_iff_each_block {X : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X) (row : Face m → ι)
    (coherent : Coherent X p row) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+1 → s∈Y) ↔
    ∀ i : ι, ∃ J : Family m, (∀ t∈J, t.card=p+2 ∧ t∉X ∧ column X p row t=i) ∧
      BlockBasis X J p row i := by
  classical
  let col := column X p row
  rw [extension_iff_selected_columns hX dimX ac]
  constructor
  · rintro ⟨J,grades,basis⟩ i
    have phys := physical_column coherent (fun t ht => (grades t ht).1)
    refine ⟨block J col i,?_,(basis_iff_blocks phys).mp basis i⟩
    intro t ht
    obtain ⟨member,label⟩ := Finset.mem_filter.mp ht
    exact ⟨(grades t member).1,(grades t member).2,label⟩
  · intro each
    choose B hB basis using each
    let J := Finset.univ.filter (fun t : Face m => t∈B (col t))
    have grades (t : Face m) (ht : t∈J) : t.card=p+2 ∧ t∉X := by
      obtain ⟨dt,off,_⟩ := hB (col t) t (Finset.mem_filter.mp ht).2
      exact ⟨dt,off⟩
    refine ⟨J,grades,(basis_iff_blocks (physical_column coherent (fun t ht => (grades t ht).1))).mpr ?_⟩
    intro i
    have eq : block J col i=B i := by
      ext t
      constructor
      · intro h
        obtain ⟨inside,label⟩ := Finset.mem_filter.mp h
        have mem := (Finset.mem_filter.mp inside).2
        change t∈B (col t) at mem
        rwa [label] at mem
      · intro h
        have label : col t=i := (hB i t h).2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,label ▸ h⟩,label⟩
    change BlockBasis X (block J col i) p row i
    rw [eq]
    exact basis i

/-- Two missing ridges joined by an edge of their Johnson adjacency graph. -/
def JohnsonEdge (X : Family m) (p : ℕ) (r s : Face m) : Prop :=
  r∉X ∧ s∉X ∧ r.card=p+1 ∧ s.card=p+1 ∧ (r ∪ s).card≤p+2

/-- The quotient identifies precisely the equivalence closure of missing-ridge
adjacency. Faces outside the missing layer give singleton classes. -/
abbrev JohnsonComponent (X : Family m) (p : ℕ) := Quot (JohnsonEdge X p)

def componentOf (X : Family m) (p : ℕ) (s : Face m) : JohnsonComponent X p :=
  Quot.mk (JohnsonEdge X p) s

/-- Canonical specialization to the actual Johnson components of the missing
ridge family, without supplying labels, a partition, or a coherence proof. -/
theorem extension_iff_johnson_components {X : Family m} (hX : IsComplex X)
    (dimX : HasDim X (p+1)) (ac : Acyclic X) :
    (∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y (p+1) ∧ Acyclic Y ∧
      ∀ s : Face m, s.card=p+1 → s∈Y) ↔
    ∀ i : JohnsonComponent X p, ∃ J : Family m,
      (∀ t∈J, t.card=p+2 ∧ t∉X ∧ column X p (componentOf X p) t=i) ∧
      BlockBasis X J p (componentOf X p) i := by
  classical
  apply extension_iff_each_block hX dimX ac (componentOf X p)
  intro r s hr hs dr ds adjacent
  exact Quot.sound ⟨hr,hs,dr,ds,adjacent⟩

end W112.ComponentBasis
