import W868Draft.FiniteConflict
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order

namespace W868.FiniteCodegree

open Set

variable {E F : Type*}

/-- Face-Ramsey positivity relative to a set of allowed edge labels. -/
def Positive (face : F → Finset E) (R : Set E) : Prop :=
  ∀ c : E → ℕ, ∃ t : F, (∀ x ∈ face t, x ∈ R) ∧
    ∀ x ∈ face t, ∀ y ∈ face t, c x = c y

private abbrev Mark (E : Type*) := Set (E × Finset E)

private def touches (M : Mark E) (x : E) : Prop := ∃ L : Finset E, (x,L) ∈ M

private def protected (face : F → Finset E) (M : Mark E) (t : F) : Prop :=
  ∃ (x y : E) (L : Finset E), (x,L) ∈ M ∧ x ∈ face t ∧ y ∈ face t ∧ y ∈ L

private def legal (face : F → Finset E) (M : Mark E) : Prop :=
  (∀ x L T, (x,L) ∈ M → (x,T) ∈ M → L = T) ∧
  (∀ x L, (x,L) ∈ M → x ∉ L) ∧
  ∀ t x, x ∈ face t → touches M x → protected face M t

private theorem protected_mono {face : F → Finset E} {M N : Mark E} (mn : M ⊆ N)
    {t : F} : protected face M t → protected face N t := by
  rintro ⟨x,y,L,h,hx,hy,hyL⟩
  exact ⟨x,y,L,mn h,hx,hy,hyL⟩

private theorem exists_max (face : F → Finset E) :
    ∃ M : Mark E, Maximal (legal face) M := by
  apply zorn_subset {M : Mark E | legal face M}
  intro C good chain
  refine ⟨⋃₀ C, ?_, fun _ h => subset_sUnion_of_mem h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x L T hL hT
    obtain ⟨P,hP,hp⟩ := mem_sUnion.mp hL
    obtain ⟨Q,hQ,hq⟩ := mem_sUnion.mp hT
    by_cases eq : P = Q
    · subst Q
      exact (good hP).1 x L T hp hq
    · rcases chain hP hQ eq with le | le
      · exact (good hQ).1 x L T (le hp) hq
      · exact (good hP).1 x L T hp (le hq)
  · rintro x L ⟨P,hP,hp⟩
    exact (good hP).2.1 x L hp
  · rintro t x hx ⟨L,hL⟩
    obtain ⟨P,hP,hp⟩ := mem_sUnion.mp hL
    exact protected_mono (subset_sUnion_of_mem hP)
      ((good hP).2.2 t x hx ⟨L,hp⟩)

private def freshFaces (face : F → Finset E) (M : Mark E) (x : E) : Set F :=
  {t | x ∈ face t ∧ ∀ y ∈ face t, ¬ touches M y}

private theorem residual_infinite {face : F → Finset E}
    (other : ∀ t x, x ∈ face t → ∃ y ∈ face t, y ≠ x)
    {M : Mark E} (mx : Maximal (legal face) M) {x : E} (hx : ¬ touches M x) :
    (freshFaces face M x).Infinite := by
  classical
  intro small
  let L := (small.toFinset.biUnion face).erase x
  let N : Mark E := insert (x,L) M
  have old : M ⊆ N := subset_insert _ _
  have new : (x,L) ∈ N := mem_insert _ _
  have sound : legal face N := by
    refine ⟨?_, ?_, ?_⟩
    · intro y A B hA hB
      rcases mem_insert_iff.mp hA with he | ha
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        rcases mem_insert_iff.mp hB with he | hb
        · exact (congrArg Prod.snd he).symm
        · exact (hx ⟨_,hb⟩).elim
      · rcases mem_insert_iff.mp hB with he | hb
        · have ey : y = x := congrArg Prod.fst he
          subst y
          exact (hx ⟨_,ha⟩).elim
        · exact mx.1.1 _ _ _ ha hb
    · intro y A hA
      rcases mem_insert_iff.mp hA with e | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact Finset.notMem_erase _ _
      · exact mx.1.2.1 _ _ h
    · rintro t y hy ⟨A,hA⟩
      by_cases h : ∃ z ∈ face t, touches M z
      · obtain ⟨z,hz,mark⟩ := h
        exact protected_mono old (mx.1.2.2 t z hz mark)
      · have he : (y,A) = (x,L) := (mem_insert_iff.mp hA).resolve_right
          (fun hm => h ⟨y,hy,A,hm⟩)
        have ey : y = x := congrArg Prod.fst he
        subst y
        have eligible : t ∈ freshFaces face M x := ⟨hy,fun z hz mark => h ⟨z,hz,mark⟩⟩
        obtain ⟨z,hz,ne⟩ := other t x hy
        exact ⟨x,z,L,new,hy,hz,Finset.mem_erase.mpr ⟨ne,
          Finset.mem_biUnion.mpr ⟨t,small.mem_toFinset.mpr eligible,hz⟩⟩⟩
  exact hx ⟨L,mx.2 sound old new⟩

/-- From any family of finite faces resisting all countable colourings, extract
a positive restriction in which every retained label lies in infinitely many
distinct retained faces. The type of labels and the type of faces may be
uncountable. Every nonempty face is required to have at least two labels. -/
theorem exists_positive_infinite_codegree (face : F → Finset E)
    (other : ∀ t x, x ∈ face t → ∃ y ∈ face t, y ≠ x)
    (pos : Positive face Set.univ) :
    ∃ R : Set E, Positive face R ∧ ∀ x ∈ R,
      {t : F | x ∈ face t ∧ ∀ y ∈ face t, y ∈ R}.Infinite := by
  classical
  obtain ⟨M,mx⟩ := exists_max face
  let R : Set E := {x | ¬ touches M x}
  refine ⟨R,?_,fun _ hx => residual_infinite other mx hx⟩
  letI : LinearOrder E := (exists_wellFoundedLT E).choose
  let out (x : E) := if h : touches M x then h.choose else ∅
  have agrees {x : E} {L : Finset E} (h : (x,L) ∈ M) : out x = L := by
    have touch : touches M x := ⟨L,h⟩
    rw [show out x = touch.choose by simp [out,touch]]
    exact mx.1.1 _ _ _ touch.choose_spec h
  have loopless (x : E) : x ∉ out x := by
    by_cases h : touches M x
    · rw [agrees h.choose_spec]
      exact mx.1.2.1 _ _ h.choose_spec
    · simp [out,h]
  obtain ⟨a,ha⟩ := W868.FiniteConflict.finite_conflicts out loopless
  intro c
  obtain ⟨t,_,mono⟩ := pos (fun z => Nat.pair (a z) (c z))
  have both (x : E) (hx : x ∈ face t) (y : E) (hy : y ∈ face t) :
      (a x,c x) = (a y,c y) := by
    simpa only [Nat.unpair_pair] using congrArg Nat.unpair (mono x hx y hy)
  refine ⟨t,?_,fun x hx y hy => congrArg Prod.snd (both x hx y hy)⟩
  intro x hx mark
  obtain ⟨p,q,L,cert,hp,hq,hit⟩ := mx.1.2.2 t x hx mark
  exact ha p q (by rw [agrees cert]; exact hit) (congrArg Prod.fst (both p hp q hq))

end W868.FiniteCodegree

#print axioms W868.FiniteCodegree.exists_positive_infinite_codegree
