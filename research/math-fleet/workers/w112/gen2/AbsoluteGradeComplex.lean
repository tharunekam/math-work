import AugmentedRelativeExact

/-! The registered reduced chain complex in finite coordinate modules. The zero
cardinal grade contains the empty simplex, so the first boundary is the
ordinary augmentation of the vertices. -/
namespace W112.AbsoluteGradeComplex

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m : ℕ}
abbrev Faces (K : Family m) (q : ℕ) := {s : Face m // s ∈ K ∧ s.card=q}

def extend {K : Family m} {q : ℕ} (c : Faces K q → ℤ) (s : Face m) : ℤ :=
  if h : s∈K ∧ s.card=q then c ⟨s,h⟩ else 0

private theorem extend_add {K : Family m} {q : ℕ} (c d : Faces K q → ℤ) (s : Face m) :
    extend (c+d) s = extend c s + extend d s := by
  by_cases h : s∈K ∧ s.card=q <;> simp [extend,h]

private theorem extend_smul {K : Family m} {q : ℕ} (k : ℤ) (c : Faces K q → ℤ) (s : Face m) :
    extend (k • c) s = k * extend c s := by
  by_cases h : s∈K ∧ s.card=q <;> simp [extend,h]

/-- Linear boundary on the actual graded faces of a finite family. -/
def boundary (K : Family m) (q : ℕ) : (Faces K (q+1) → ℤ) →ₗ[ℤ] (Faces K q → ℤ) where
  toFun c s := bd (extend c) s.val
  map_add' c d := by
    funext s
    simp only [bd,extend_add,mul_add,Finset.sum_add_distrib,Pi.add_apply]
  map_smul' k c := by
    funext s
    change (∑ v ∈ Finset.univ \ s.val,sgn (insert v s.val) v * extend (k • c) (insert v s.val)) =
      k * ∑ v ∈ Finset.univ \ s.val,sgn (insert v s.val) v * extend c (insert v s.val)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [extend_smul]
    ring

private theorem live {K : Family m} {q : ℕ} (c : Faces K q → ℤ) {s : Face m}
    (ne : extend c s ≠ 0) : s∈K ∧ s.card=q := by
  by_contra h
  exact ne (by simp [extend,h])

private theorem restrict_extend {K : Family m} {q : ℕ} {c : Face m → ℤ}
    (hc : ∀ s, c s ≠ 0 → s∈K ∧ s.card=q) :
    extend (fun s : Faces K q => c s.val) = c := by
  funext s
  by_cases h : s∈K ∧ s.card=q
  · simp [extend,h]
  · have z : c s=0 := by by_contra nz;exact h (hc s nz)
    simp [extend,h,z]

def Down (K : Family m) : Prop := ∀ ⦃s t : Face m⦄, s∈K → t⊆s → t∈K

private theorem boundary_live {K : Family m} (down : Down K) {q : ℕ}
    (c : Faces K (q+1) → ℤ) {t : Face m} (nz : bd (extend c) t ≠ 0) :
    t∈K ∧ t.card=q := by
  have gr : Grade (q+1) (extend c) := fun _ h => (live c h).2
  refine ⟨?_,W112.AugmentedRelativeExact.boundary_grade gr _ nz⟩
  by_contra h
  apply nz
  unfold bd
  apply Finset.sum_eq_zero
  intro v _
  have z : extend c (insert v t)=0 := by
    by_contra hn
    exact h (down (live c hn).1 (Finset.subset_insert _ _))
  rw [z,mul_zero]

/-- Extending by zero intertwines the finite chain differential and the
registered signed boundary at every physical face, including the empty face. -/
theorem extend_boundary {K : Family m} (down : Down K) (q : ℕ) (c : Faces K (q+1) → ℤ) :
    extend (boundary K q c) = bd (extend c) :=
  restrict_extend (fun _ nz => boundary_live down c nz)

theorem boundary_squared {K : Family m} (down : Down K) (q : ℕ) (c : Faces K (q+2) → ℤ) :
    boundary K q (boundary K (q+1) c) = 0 := by
  funext s
  change bd (extend (boundary K (q+1) c)) s.val=0
  rw [extend_boundary down]
  exact bd_bd _ _

private theorem augmented_down {X : Family m} (cx : IsComplex X) : Down (insert ∅ X) := by
  intro s t hs sub
  rcases Finset.eq_empty_or_nonempty t with rfl | pos
  · exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hs with eq | old
  · obtain ⟨v,hv⟩ := pos
    exact False.elim (Finset.notMem_empty v (eq ▸ sub hv))
  · exact Finset.mem_insert_of_mem (cx.2 s old t pos sub)

private theorem registered_chain {X : Family m} {q : ℕ} (c : Faces (insert ∅ X) (q+1) → ℤ) :
    IsChain X q (extend c) := by
  intro s nz
  obtain ⟨mem,sz⟩ := live c nz
  refine ⟨?_,sz⟩
  rcases Finset.mem_insert.mp mem with empty | old
  · rw [empty,Finset.card_empty] at sz
    omega
  · exact old

/-- Registered acyclicity, grade by grade, is exactness of the differential
on actual finite integral simplex chains. -/
theorem registered_acyclic_iff_exact {X : Family m} (cx : IsComplex X) :
    Acyclic X ↔ ∀ q, Function.Exact (boundary (insert ∅ X) (q+1)) (boundary (insert ∅ X) q) := by
  have down := augmented_down cx
  constructor
  · intro ac q c
    constructor
    · intro z
      have closed (s : Face m) : bd (extend c) s=0 := by
        rw [←extend_boundary down q c,z]
        simp [extend]
      obtain ⟨d,hd,he⟩ := ac q (extend c) (registered_chain c) closed
      let rep : Faces (insert ∅ X) (q+2) → ℤ := fun s => d s.val
      have er : extend rep=d := restrict_extend (fun s h => ⟨Finset.mem_insert_of_mem (hd s h).1,(hd s h).2⟩)
      refine ⟨rep,?_⟩
      funext s
      change bd (extend rep) s.val=c s
      rw [er,he]
      simp [extend,s.property]
    · rintro ⟨d,rfl⟩
      exact boundary_squared down q d
  · intro ex q c hc z
    let rep : Faces (insert ∅ X) (q+1) → ℤ := fun s => c s.val
    have er : extend rep=c := restrict_extend (fun s h => ⟨Finset.mem_insert_of_mem (hc s h).1,(hc s h).2⟩)
    have closed : boundary (insert ∅ X) q rep=0 := by
      funext s
      change bd (extend rep) s.val=0
      rw [er]
      exact z _
    obtain ⟨d,hd⟩ := (ex q rep).mp closed
    refine ⟨extend d,registered_chain d,?_⟩
    intro s
    rw [←extend_boundary down (q+1) d,hd,er]

/-- The boundary out of singleton chains surjects onto the augmentation as
soon as one registered vertex is present. -/
theorem augmentation_surjective {X : Family m} (a : Fin m) (present : {a} ∈ X) :
    Function.Surjective (boundary (insert ∅ X) 0) := by
  classical
  intro y
  let e : Faces (insert ∅ X) 0 := ⟨∅,Finset.mem_insert_self _ _,Finset.card_empty⟩
  let c : Faces (insert ∅ X) 1 → ℤ := fun s => if s.val={a} then 1 else 0
  have ec : extend c = (fun t => if insert a (∅ : Face m)=t then (1 : ℤ) else 0) := by
    funext t
    by_cases eq : t={a}
    · subst t
      simp [c,extend,present]
    · simp [c,extend,eq,Ne.symm eq]
  have one : boundary (insert ∅ X) 0 c e=1 := by
    change bd (extend c) ∅ = 1
    rw [ec,bd_unit_insert _ (Finset.notMem_empty a),sgn_self_insert]
    simp [sgn]
  refine ⟨(y e) • c,?_⟩
  funext t
  have eq : t=e := Subtype.ext (Finset.card_eq_zero.mp t.property.2)
  rw [eq,map_smul,Pi.smul_apply,one,smul_eq_mul,mul_one]

end W112.AbsoluteGradeComplex
