import MixedDifferenceFaces

namespace OMA.MixedDifferenceFaces
open Finset
open scoped BigOperators Pointwise

variable {G V X H I : Type*} [AddCommGroup G] [AddCommGroup V]
  [Fintype I] [DecidableEq I]

private theorem integer_multiple_preserves_law {m : ℕ} {D : Set G} {f : G → V}
    (k : ℤ) (law : IsAddFreimanHom m D Set.univ f) :
    IsAddFreimanHom m D Set.univ (fun x => k • f x) := by
  let scale : V →+ V :=
    { toFun := fun v => k • v
      map_zero' := smul_zero _
      map_add' := fun _ _ => smul_add _ _ _ }
  have hom : IsAddFreimanHom m (Set.univ : Set V) Set.univ scale :=
    AddHomClass.isAddFreimanHom scale (fun _ _ => Set.mem_univ _)
  exact hom.comp law

private theorem sum_preserves_law {A : Type*} {m : ℕ} {D : Set G}
    (t : Finset A) (f : A → G → V) (laws : ∀ a ∈ t, IsAddFreimanHom m D Set.univ (f a)) :
    IsAddFreimanHom m D Set.univ (fun x => ∑ a ∈ t, f a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [sum_empty] using
      (isAddFreimanHom_const (n := m) (A := D) (Set.mem_univ (0 : V)))
  | @insert a t fresh ih =>
    have h := (laws a (mem_insert_self a t)).add
      (ih (fun b hb => laws b (mem_insert_of_mem hb)))
    have widen := h.superset (Set.subset_univ _)
    have eq : (f a + (fun x => ∑ b ∈ t, f b x)) = (fun x => f a x + ∑ b ∈ t, f b x) := by
      funext x
      rfl
    rw [eq] at widen
    simpa only [sum_insert fresh] using widen

/-- Integer alternating sums and each grouped proper face retain the
original Freiman order on their common actual domain. This also applies
to mixed outputs in arbitrary abelian groups. -/
theorem all_faces_inherit_vertex_laws {m : ℕ} (D : Set G) (F : (I → X) → H → V)
    (a : I → X) (x : G → I → X) (z : G → H)
    (laws : ∀ S : Finset I, IsAddFreimanHom m D Set.univ
      (fun u => F (vertex S a (x u)) (z u))) :
    IsAddFreimanHom m D Set.univ (fun u => mixed F a (x u) (z u)) ∧
      ∀ i, IsAddFreimanHom m D Set.univ (fun u => face F a (x u) (z u) i) := by
  classical
  have terms (S : Finset I) : IsAddFreimanHom m D Set.univ (fun u => term F a (x u) (z u) S) :=
    integer_multiple_preserves_law _ (laws S)
  constructor
  · exact sum_preserves_law univ (fun S u => term F a (x u) (z u) S) (fun S _ => terms S)
  · intro i
    let select (S : Finset I) (u : G) := if missing S=some i then term F a (x u) (z u) S else 0
    have selected (S : Finset I) : IsAddFreimanHom m D Set.univ (select S) := by
      by_cases h : missing S=some i
      · simpa only [select, if_pos h] using terms S
      · simpa only [select, if_neg h] using
          (isAddFreimanHom_const (n := m) (A := D) (Set.mem_univ (0 : V)))
    have sumLaw := sum_preserves_law univ select (fun S _ => selected S)
    exact sumLaw.neg.superset (Set.subset_univ _)

/-- Every genuine horizontal line of the residual mixed and proper-face
maps inherits the source law. When a mask omits the varying coordinate
its original vertex is constant on the entire line. -/
theorem original_horizontal_face_laws {m : ℕ} (A : Set ((I → G) × H)) (F : (I → G) → H → V)
    (source : ∀ i w z, IsAddFreimanHom m {u | (Function.update w i u,z) ∈ A} Set.univ
      (fun u => F (Function.update w i u) z))
    (T : Set G) (a w : I → G) (i : I) (z : H)
    (actual : ∀ u ∈ T, ∀ S : Finset I, (vertex S a (Function.update w i u),z) ∈ A) :
    IsAddFreimanHom m T Set.univ (fun u => mixed F a (Function.update w i u) z) ∧
      ∀ j, IsAddFreimanHom m T Set.univ (fun u => face F a (Function.update w i u) z j) := by
  classical
  apply all_faces_inherit_vertex_laws
  intro S
  by_cases h : i ∈ S
  · have commutes (u : G) : vertex S a (Function.update w i u) =
        Function.update (vertex S a w) i u := by
      funext k
      by_cases eq : k=i
      · subst k
        simp [vertex,h]
      · simp [vertex,Function.update_of_ne eq]
    have inside : T ⊆ {u | (Function.update (vertex S a w) i u,z) ∈ A} := by
      intro u hu
      change (Function.update (vertex S a w) i u,z) ∈ A
      rw [←commutes u]
      exact actual u hu S
    have law := IsAddFreimanHom.subset inside (source i (vertex S a w) z)
      (fun _ _ => Set.mem_univ _)
    simpa only [commutes] using law
  · have fixed (u : G) : vertex S a (Function.update w i u) = vertex S a w := by
      funext k
      by_cases eq : k=i
      · subst k
        simp [vertex,h]
      · simp [vertex,Function.update_of_ne eq]
    simpa only [fixed] using
      (isAddFreimanHom_const (n := m) (A := T) (Set.mem_univ (F (vertex S a w) z)))

/-- The same genuine marked-height domain retains the Freiman laws of
the mixed difference and every lower face, with no support extension. -/
theorem original_vertical_face_laws {m : ℕ} (A : Set ((I → X) × G)) (F : (I → X) → G → V)
    (source : ∀ w, IsAddFreimanHom m {u | (w,u) ∈ A} Set.univ (F w))
    (T : Set G) (a w : I → X) (actual : ∀ u ∈ T, ∀ S : Finset I, (vertex S a w,u) ∈ A) :
    IsAddFreimanHom m T Set.univ (fun u => mixed F a w u) ∧
      ∀ j, IsAddFreimanHom m T Set.univ (fun u => face F a w u j) := by
  apply all_faces_inherit_vertex_laws
  intro S
  exact IsAddFreimanHom.subset (fun u hu => actual u hu S)
    (source (vertex S a w)) (fun _ _ => Set.mem_univ _)


/-- The two genuine height evaluations form one vector Freiman map on
the shared retained horizontal row. The next-dimensional cover can
therefore use one list index for both endpoint values. -/
theorem paired_original_height_law {m : ℕ} (A : Set ((I → G) × H)) (F : (I → G) → H → V)
    (source : ∀ i w z, IsAddFreimanHom m {u | (Function.update w i u,z) ∈ A} Set.univ
      (fun u => F (Function.update w i u) z))
    (T : Set G) (a w : I → G) (i : I) (s t : H)
    (joint : ∀ u ∈ T, ∀ S : Finset I,
      (vertex S a (Function.update w i u),s) ∈ A ∧
      (vertex S a (Function.update w i u),t) ∈ A) :
    IsAddFreimanHom m T Set.univ (fun u =>
      (mixed F a (Function.update w i u) s, mixed F a (Function.update w i u) t)) := by
  have left := (original_horizontal_face_laws A F source T a w i s
    (fun u hu S => (joint u hu S).1)).1
  have right := (original_horizontal_face_laws A F source T a w i t
    (fun u hu S => (joint u hu S).2)).1
  exact (left.prodMk right).superset (Set.subset_univ _)

end OMA.MixedDifferenceFaces
