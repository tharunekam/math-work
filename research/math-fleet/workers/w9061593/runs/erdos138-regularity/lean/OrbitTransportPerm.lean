import Init

namespace E138Regularity.Higher

private theorem separate_heads {J S : Type} (js : List J) (a : J → S) (blocks : J → List S) :
    (js.flatMap (fun j => a j :: blocks j)).Perm (js.map a ++ js.flatMap blocks) := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    simp only [List.flatMap_cons,List.map_cons,List.cons_append]
    apply List.Perm.cons
    exact (ih.append_left (blocks j)).trans
      (List.perm_append_comm_assoc (blocks j) (js.map a) (js.flatMap blocks))

/-- Finite Fubini without coefficient assumptions or distinctness
assumptions on either input list. Every multiplicity is preserved. -/
theorem orbit_grid_transpose {X J S : Type} (xs : List X) (js : List J) (F : X → J → S) :
    (xs.flatMap (fun x => js.map (F x))).Perm
      (js.flatMap (fun j => xs.map (fun x => F x j))) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_cons]
    exact (ih.append_left (js.map (F x))).trans
      (separate_heads js (F x) (fun j => xs.map (fun y => F y j))).symm

private theorem join_rows {J S : Type} (js : List J) (f g : J → List S)
    (per : ∀ j, (f j).Perm (g j)) : (js.flatMap f).Perm (js.flatMap g) := by
  induction js with
  | nil => exact .nil
  | cons j js ih => exact (per j).append ih

/-- Moving the start of an orbit to its endpoint preserves the entire
multiset of labeled incidences. The label may retain start, endpoint,
unit-dual weight and arbitrary quadratic phase at that exact start. -/
theorem orbit_start_endpoint_transport {X J S : Type}
    (xs : List X) (js : List J) (shift back : J → X → X)
    (translation : ∀ j, (xs.map (shift j)).Perm xs)
    (inverse : ∀ j a, back j (shift j a) = a) (F : J → X → X → S) :
    (xs.flatMap (fun a => js.map (fun j => F j a (shift j a)))).Perm
      (xs.flatMap (fun x => js.map (fun j => F j (back j x) x))) := by
  have row (j : J) :
      (xs.map (fun a => F j a (shift j a))).Perm (xs.map (fun x => F j (back j x) x)) := by
    have translated := (translation j).map (fun x => F j (back j x) x)
    simpa only [List.map_map,Function.comp_def,inverse] using translated
  exact (orbit_grid_transpose xs js (fun a j => F j a (shift j a))).trans
    ((join_rows js _ _ row).trans
      (orbit_grid_transpose xs js (fun x j => F j (back j x) x)).symm)

end E138Regularity.Higher
