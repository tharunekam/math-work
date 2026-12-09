import HomogeneousSlots

namespace Erickson.Homogeneous

open Finset

abbrev Vertex (A B : Type*) := Option (A ⊕ B)

def leftSet {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset A := univ.filter fun i => some (.inl i) ∈ U

def rightSet {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) : Finset B := univ.filter fun j => some (.inr j) ∈ U

def pattern {A B : Type*} [DecidableEq A] [DecidableEq B] :
    Vertex A B → Vertex A B → Option (Raw A B)
  | none,none => none
  | none,some (.inl i) | some (.inl i),none => some (.inr (.inl i))
  | none,some (.inr j) | some (.inr j),none => some (.inr (.inr (.inr (.inl j))))
  | some (.inl i),some (.inl j) => some (.inl {i,j})
  | some (.inr i),some (.inr j) => some (.inr (.inr (.inl {i,j})))
  | some (.inl i),some (.inr j) | some (.inr j),some (.inl i) =>
    some (.inr (.inr (.inr (.inr (i,j)))))

theorem pattern_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (u v : Vertex A B) : pattern u v = pattern v u := by
  rcases u with _ | (i|j) <;> rcases v with _ | (k|l) <;> simp [pattern,Finset.pair_comm]

theorem raw_realized {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (U : Finset (Vertex A B)) (hu : none ∈ U) (w : Raw A B) :
    w ∈ rawPalette (leftSet U) (rightSet U) ↔
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ pattern x y = some w := by
  constructor
  · intro h
    rcases w with q | (i | (q | (j | ⟨i,j⟩)))
    · have hq : q ∈ (leftSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inl i),by simpa [leftSet] using hi,some (.inl j),by simpa [leftSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inl k)) e⟩
    · exact ⟨none,hu,some (.inl i),by simpa [rawPalette,leftSet] using h,by simp,rfl⟩
    · have hq : q ∈ (rightSet U).powersetCard 2 := by simpa [rawPalette] using h
      obtain ⟨i,hi,j,hj,hn,e⟩ := pair_tokens.mp hq
      exact ⟨some (.inr i),by simpa [rightSet] using hi,some (.inr j),by simpa [rightSet] using hj,
        by simpa using hn,congrArg (fun k => some (Sum.inr (Sum.inr (Sum.inl k)))) e⟩
    · exact ⟨none,hu,some (.inr j),by simpa [rawPalette,rightSet] using h,by simp,rfl⟩
    · have mem : some (.inl i : A ⊕ B) ∈ U ∧ some (.inr j : A ⊕ B) ∈ U := by
        simpa [rawPalette,leftSet,rightSet] using h
      exact ⟨_,mem.1,_,mem.2,by simp,rfl⟩
  · rintro ⟨x,hx,y,hy,hn,he⟩
    rcases x with _ | (i|j) <;> rcases y with _ | (k|l)
    · exact (hn rfl).elim
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hy
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,leftSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inl_mem_disjSum,pair_tokens]
      exact ⟨i,by simpa [leftSet] using hx,k,by simpa [leftSet] using hy,by simpa using hn,rfl⟩
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simpa [rawPalette,rightSet] using hx
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp [rawPalette,leftSet,rightSet,hx,hy]
    · simp only [pattern, Option.some.injEq] at he
      subst w
      simp only [rawPalette,inr_mem_disjSum,inl_mem_disjSum,pair_tokens]
      exact ⟨j,by simpa [rightSet] using hx,l,by simpa [rightSet] using hy,by simpa using hn,rfl⟩

def render {A B : Type*} (g : Modes) : Raw A B → Option (Colored A B)
  | .inl (x) => (g.leftEdges.paint x).map (fun z => .inl (z))
  | .inr (.inl (x)) => (g.leftMarks.paint x).map (fun z => .inr (.inl (z)))
  | .inr (.inr (.inl (x))) => (g.rightEdges.paint x).map (fun z => .inr (.inr (.inl (z))))
  | .inr (.inr (.inr (.inl (x)))) => (g.rightMarks.paint x).map (fun z => .inr (.inr (.inr (.inl (z)))))
  | .inr (.inr (.inr (.inr (x)))) => (g.cross.paint x).map (fun z => .inr (.inr (.inr (.inr (z)))))

theorem rendered_mem {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (S : Finset A) (T : Finset B) (q : Colored A B) :
    some q ∈ palette g S T ↔ ∃ w ∈ rawPalette S T, render g w = some q := by
  constructor
  · intro h
    rcases q with z | (z | (z | (z | z)))
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inl (x),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inl (x)),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inl (x))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inl (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
    · simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support] at h
      obtain ⟨x,hx,he⟩ := h
      exact ⟨.inr (.inr (.inr (.inr (x)))),by simpa [rawPalette] using hx,by simp [render,he]⟩
  · rintro ⟨w,hw,he⟩
    rcases w with x | (x | (x | (x | x)))
    · cases hx : g.leftEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.leftMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightEdges.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.rightMarks.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inl_mem_disjSum,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩
    · cases hx : g.cross.paint x with
      | none => simp [render,hx] at he
      | some z =>
        simp only [render,hx,Option.map_some,Option.some.injEq] at he
        subst q
        simp only [palette,some_mem_insertNone,inr_mem_disjSum,Mode.mem_support]
        exact ⟨x,by simpa [rawPalette] using hw,hx⟩

def edge {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : Option (Colored A B) :=
  if u=v then none else (pattern u v).bind (render g)

theorem edge_symm {A B : Type*} [DecidableEq A] [DecidableEq B]
    (g : Modes) (u v : Vertex A B) : edge g u v = edge g v u := by
  by_cases h : u=v
  · subst v
    rfl
  · have hvu : v ≠ u := Ne.symm h
    simp only [edge,if_neg h,if_neg hvu]
    rw [pattern_symm u v]

def realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base : C) (U : Finset V) :=
  insert base (((U ×ˢ U).filter fun z => z.1 ≠ z.2).image (fun z => edgeFn z.1 z.2))

theorem mem_realized {V C : Type*} [DecidableEq V] [DecidableEq C]
    (edgeFn : V → V → C) (base q : C) (U : Finset V) :
    q ∈ realized edgeFn base U ↔ q=base ∨ ∃ u ∈ U, ∃ v ∈ U, u≠v ∧ edgeFn u v=q := by
  simp only [realized,mem_insert,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

theorem exact_palette {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    realized (edge g) none U = palette g (leftSet U) (rightSet U) := by
  ext q
  cases q with
  | none => simp [realized,palette]
  | some q =>
    rw [mem_realized, rendered_mem]
    simp only [Option.some_ne_none,false_or]
    constructor
    · rintro ⟨u,hu',v,hv,hn,e⟩
      cases h : pattern u v with
      | none => simp [edge,hn,h] at e
      | some w =>
        exact ⟨w,(raw_realized U hu w).mpr ⟨u,hu',v,hv,hn,h⟩,by simpa [edge,hn,h] using e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,hu',v,hv,hn,h⟩ := (raw_realized U hu w).mp hw
      exact ⟨u,hu',v,hv,hn,by simpa [edge,hn,h] using e⟩

theorem actual_palette_card {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [DecidableEq (Option (Colored A B))]
    (g : Modes) (U : Finset (Vertex A B)) (hu : none ∈ U) :
    (realized (edge g) none U).card = g.mass (leftSet U).card (rightSet U).card := by
  rw [exact_palette g U hu,palette_card]

end Erickson.Homogeneous
