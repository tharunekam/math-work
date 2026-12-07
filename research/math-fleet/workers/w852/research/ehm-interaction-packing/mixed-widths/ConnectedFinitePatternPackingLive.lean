import Mathlib

section SourceWellFoundedColoring

/-! Well-founded greedy coloring with a second coordinate for ties. -/

namespace OrdinalRay

universe u v w

/-- Any directed constraint from a vertex to an earlier vertex can be solved
by avoiding that vertex's color. A second label can already separate some
constraints. No compatibility assumption on colors at unrelated vertices is needed. -/
theorem wellFounded_pair_coloring {V : Type u} {C : Type v} {D : Type w}
    (rel : V → V → Prop) (wf : WellFounded rel) (edge : V → V → Prop) (label : V → D)
    (split : ∀ x y, x ≠ y → edge x y → rel y x ∨ label x ≠ label y)
    (available : ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy) :
    ∃ color : V → C × D, ∀ x y, x ≠ y → edge x y → color x ≠ color y := by
  let pick (x : V) (prev : ∀ y, rel y x → C) := Classical.choose (available x prev)
  let first : V → C := wf.fix pick
  have unfold_first (x : V) : first x = pick x (fun y _ => first y) :=
    WellFounded.fix_eq _ _ _
  refine ⟨fun x => (first x, label x), ?_⟩
  intro x y xy e same
  cases split x y xy e with
  | inl h =>
    have avoid := Classical.choose_spec (available x (fun y _ => first y)) y h e
    exact avoid ((unfold_first x).symm.trans (congrArg Prod.fst same))
  | inr h => exact h (congrArg Prod.snd same)

/-- A palette escaping every J-indexed family supplies a color at each earlier-neighbor set. -/
theorem available_of_indexed_enumeration {V : Type u} {C : Type v} {J : Type w} (base : C)
    (avoid : ∀ f : J → C, ∃ c : C, ∀ n, c ≠ f n)
    (rel : V → V → Prop) (edge : V → V → Prop)
    (enumerate : ∀ x, J → Option { y : V // rel y x ∧ edge x y })
    (covers : ∀ x y (hy : rel y x) (e : edge x y), ∃ n, enumerate x n = some ⟨y, hy, e⟩) :
    ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy := by
  intro x prev
  let colors (n : J) : C := match enumerate x n with
    | none => base
    | some z => prev z.val z.property.left
  cases avoid colors with
  | intro c hc =>
    refine ⟨c, ?_⟩
    intro y hy e
    cases covers x y hy e with
    | intro n hn =>
      have eq : colors n = prev y hy := by
        change (match enumerate x n with | none => base | some z => prev z.val z.property.left) = _
        rw [hn]
      exact fun same => hc n (same.trans eq.symm)

/-- Countably indexed successor lists give the corresponding availability principle. -/
theorem available_of_enumeration {V : Type u} {C : Type v} (base : C)
    (avoid : ∀ f : Nat → C, ∃ c : C, ∀ n, c ≠ f n)
    (rel : V → V → Prop) (edge : V → V → Prop)
    (enumerate : ∀ x, Nat → Option { y : V // rel y x ∧ edge x y })
    (covers : ∀ x y (hy : rel y x) (e : edge x y), ∃ n, enumerate x n = some ⟨y, hy, e⟩) :
    ∀ x (prev : ∀ y, rel y x → C), ∃ c : C,
      ∀ y (hy : rel y x), edge x y → c ≠ prev y hy :=
  available_of_indexed_enumeration base avoid rel edge enumerate covers

end OrdinalRay



end SourceWellFoundedColoring
section SourceIndexedMapColoring

/-! Proper colorings for well-ordered directed graphs with neighbors indexed by
an arbitrary type, including uncountable index sets. -/

namespace OrdinalRay

universe u v w

/-- Apply a finite word of edge labels, with the leading label applied last. -/
def followWord {V : Type u} {J : Type w} (step : V → J → Option V) (i : V) : List J → Option V
  | [] => some i
  | n :: word => match followWord step i word with
    | none => none
    | some x => step x n

/-- Only the labels that actually occur at a vertex need avoid its first color. -/
theorem color_indexed_map_local_palette {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) (base : C)
    (avoid : ∀ x (g : J → C), ∃ c : C, ∀ n, (∃ y, step x n = some y) → c ≠ g n) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y := by
  let reach (i x : V) := ∃ w, followWord step i w = some x
  have start (x : V) : reach x x := ⟨[], rfl⟩
  let best (x : V) := minimum (fun i => reach i x) ⟨x, start x⟩
  let leader (x : V) := Classical.choose (best x)
  have spec (x : V) : reach (leader x) x ∧ ∀ i, reach i x → ¬ r i (leader x) :=
    Classical.choose_spec (best x)
  let word (x : V) := Classical.choose (spec x).left
  have trace (x : V) : followWord step (leader x) (word x) = some x :=
    Classical.choose_spec (spec x).left
  let rel (y x : V) := r (leader y) (leader x)
  let edge (x y : V) := ∃ n, step x n = some y
  have split (x y : V) (ne : x ≠ y) (e : edge x y) : rel y x ∨ word x ≠ word y := by
    cases e with
    | intro n h =>
      have reaches : reach (leader x) y := by
        refine ⟨n :: word x, ?_⟩
        change (match followWord step (leader x) (word x) with
          | none => none | some z => step z n) = some y
        rw [trace x]
        exact h
      cases trich (leader y) (leader x) with
      | inl lt => exact Or.inl lt
      | inr rest =>
        cases rest with
        | inl same =>
          refine Or.inr (fun equal => ne ?_)
          have hy := trace y
          rw [same, ← equal] at hy
          exact Option.some.inj ((trace x).symm.trans hy)
        | inr gt => exact False.elim ((spec y).right _ reaches gt)
  let : (p : Prop) → Decidable p := Classical.propDecidable
  let en (x : V) (n : J) : Option {y : V // rel y x ∧ edge x y} :=
    if h : ∃ y : V, rel y x ∧ step x n = some y then
      some ⟨Classical.choose h, (Classical.choose_spec h).left, n, (Classical.choose_spec h).right⟩
    else none
  have covers (x y : V) (hy : rel y x) (e : edge x y) :
      ∃ n, step x n = some y ∧ en x n = some ⟨y, hy, e⟩ := by
    cases e with
    | intro n hn =>
      have ok : ∃ z : V, rel z x ∧ step x n = some z := ⟨y, hy, hn⟩
      have same : Classical.choose ok = y := Option.some.inj ((Classical.choose_spec ok).right.symm.trans hn)
      refine ⟨n, hn, ?_⟩
      dsimp only [en]
      rw [dite_eq_left ok]
      exact congrArg some (Subtype.ext same)
  apply wellFounded_pair_coloring rel (InvImage.wf leader wf) edge word split
  intro x prev
  let colors (n : J) : C := match en x n with
    | none => base
    | some z => prev z.val z.property.left
  cases avoid x colors with
  | intro c hc =>
    refine ⟨c, ?_⟩
    intro y hy h
    cases covers x y hy h with
    | intro n data =>
      have val : colors n = prev y hy := by
        change (match en x n with | none => base | some z => prev z.val z.property.left) = _
        rw [data.right]
      exact fun same => hc n ⟨y, data.left⟩ (same.trans val.symm)

/-- A palette escaping every family indexed by J is sufficient. -/
theorem color_indexed_map {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) (base : C)
    (avoid : ∀ g : J → C, ∃ c : C, ∀ n, c ≠ g n) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → (∃ n, step x n = some y) →
      color x ≠ color y :=
  color_indexed_map_local_palette r wf trich minimum step base (fun _ g => by
    cases avoid g with
    | intro c h => exact ⟨c, fun n _ => h n⟩)

/-- Diagonal complementation gives an escaping palette for every index type. -/
theorem indexed_boolean_sequences_escape {J : Type w} (g : J → J → Bool) :
    ∃ c : J → Bool, ∀ j, c ≠ g j := by
  refine ⟨fun j => !(g j j), ?_⟩
  intro j eq
  have point := congrFun eq j
  change (!(g j j)) = g j j at point
  cases h : g j j <;> simp [h] at point

/-- A concrete proper coloring for arbitrary index types, with no regularity assumption. -/
theorem boolean_coloring_of_indexed_edges {V : Type u} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (step : V → J → Option V) :
    ∃ color : V → (J → Bool) × List J, ∀ x y, x ≠ y →
      (∃ j, step x j = some y) → color x ≠ color y :=
  color_indexed_map r wf trich minimum step (fun _ => false) indexed_boolean_sequences_escape

end OrdinalRay



end SourceIndexedMapColoring
section SourceIndexedMapPresentation

/-! Convert local embeddings of arbitrary successor sets into a single indexed
presentation and color the resulting relation on its original vertex set. -/

namespace OrdinalRay

universe u v w

/-- A family of injections from outgoing neighbors to J enumerates exactly the edges.
The empty successor set and an empty index type are permitted. -/
theorem enumerate_injected_successors {V : Type u} {J : Type w}
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b) :
    ∃ step : V → J → Option V, ∀ x y, edge x y ↔ ∃ j, step x j = some y := by
  let : (p : Prop) → Decidable p := Classical.propDecidable
  let S (x : V) := {y : V // edge x y}
  let step (x : V) (j : J) : Option V :=
    if h : ∃ a : S x, index x a = j then some (Classical.choose h).val else none
  refine ⟨step, ?_⟩
  intro x y
  constructor
  · intro hy
    let a : S x := ⟨y, hy⟩
    have h : ∃ b : S x, index x b = index x a := ⟨a, rfl⟩
    refine ⟨index x a, ?_⟩
    dsimp only [step]
    rw [dite_eq_left h]
    exact congrArg some (congrArg Subtype.val (injective x _ a (Classical.choose_spec h)))
  · intro witness
    cases witness with
    | intro j eq =>
      cases Classical.em (∃ a : S x, index x a = j) with
      | inl h =>
        dsimp only [step] at eq
        rw [dite_eq_left h] at eq
        exact (Option.some.inj eq) ▸ (Classical.choose h).property
      | inr h =>
        dsimp only [step] at eq
        rw [dite_eq_right h] at eq
        cases eq

/-- A proper coloring uses only local bounds on the sizes of successor sets. -/
theorem color_locally_injected_map {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b)
    (base : C) (avoid : ∀ g : J → C, ∃ c, ∀ j, c ≠ g j) :
    ∃ color : V → C × List J, ∀ x y, x ≠ y → edge x y → color x ≠ color y := by
  cases enumerate_injected_successors edge index injective with
  | intro step presents =>
    cases color_indexed_map r wf trich minimum step base avoid with
    | intro color proper =>
      exact ⟨color, fun x y ne h => proper x y ne ((presents x y).mp h)⟩

/-- Choose a large free class when every coloring into the constructed palette
has a large fiber. Largeness may be cardinality, or any predicate with this property. -/
theorem free_class_of_local_injections {V : Type u} {C : Type v} {J : Type w}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (edge : V → V → Prop) (index : ∀ x, {y : V // edge x y} → J)
    (injective : ∀ x a b, index x a = index x b → a = b)
    (base : C) (avoid : ∀ g : J → C, ∃ c, ∀ j, c ≠ g j)
    (large : (V → Prop) → Prop)
    (pigeonhole : ∀ f : V → C × List J, ∃ c, large (fun x => f x = c)) :
    ∃ A : V → Prop, large A ∧ ∀ x y, A x → A y → x ≠ y → ¬ edge x y := by
  cases color_locally_injected_map r wf trich minimum edge index injective base avoid with
  | intro color proper =>
    cases pigeonhole color with
    | intro c hc =>
      exact ⟨fun x => color x = c, hc, fun x y hx hy ne h => proper x y ne h (hx.trans hy.symm)⟩

end OrdinalRay



end SourceIndexedMapPresentation
section SourceBoundedMapFreeSet

/-! Free subsets for set maps with any infinite bound on their outgoing degrees,
when the cofinality of the target cardinal exceeds the successor of that bound. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A locally μ-bounded set mapping on a well-order admits a free subset of size
at least κ if the cofinality of κ is greater than the successor of μ. -/
theorem free_set_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (large : κ ≤ #V)
    (cof : Order.succ μ < κ.ord.cof) (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  let J := μ.ord.ToType
  let C := (Order.succ μ).ord.ToType
  have sizeJ : #J = μ := by simp [J]
  have sizeC : #C = Order.succ μ := by simp [C]
  let : Infinite J := Cardinal.aleph0_le_mk_iff.mp (by rwa [sizeJ])
  have positive : μ ≠ 0 := ((Cardinal.aleph0_pos).trans_le infinite).ne'
  have larger : μ < Order.succ μ := Order.lt_succ μ
  have Cnonempty : Nonempty C := Cardinal.mk_ne_zero_iff.mp
    (by rw [sizeC]; exact (bot_le.trans_lt larger).ne')
  let e (x : V) : F x ↪ J := ((Cardinal.le_def (F x) J).mp (by rw [sizeJ]; exact small x)).some
  have avoid (g : J → C) : ∃ c : C, ∀ j, c ≠ g j := by
    by_contra! no
    have surj : Function.Surjective g := fun c => by
      obtain ⟨j, eq⟩ := no c
      exact ⟨j, eq.symm⟩
    have bound := Cardinal.mk_le_of_surjective surj
    rw [sizeC, sizeJ] at bound
    exact larger.not_ge bound
  have minimum (P : V → Prop) (nonempty : ∃ x, P x) :
      ∃ x, P x ∧ ∀ y, P y → ¬ y < x :=
    wellFounded_lt.has_min {x | P x} nonempty
  obtain ⟨color, proper⟩ := color_locally_injected_map (fun a b : V => a < b)
    wellFounded_lt lt_trichotomy minimum (fun x y => y ∈ F x)
    (fun x y => e x y) (fun x _ _ eq => (e x).injective eq) Cnonempty.some avoid
  have palette : #(C × List J) = Order.succ μ := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_list_eq_mk, sizeC, sizeJ]
    exact Cardinal.mul_eq_left (infinite.trans larger.le) larger.le positive
  have kinf : ℵ₀ ≤ κ := infinite.trans (larger.le.trans (cof.le.trans (Ordinal.cof_ord_le κ)))
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card color κ large kinf (by rwa [palette])
  refine ⟨color ⁻¹' {c}, hc, ?_⟩
  intro x hx y hy ne h
  change color x = c at hx
  change color y = c at hy
  exact proper x y ne h (hx.trans hy.symm)

end OrdinalRay



end SourceBoundedMapFreeSet
section SourceSingularCardinalLayers

/-! Cardinal bounds for constructing an independent set at a singular cardinal. -/

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

universe u

/-- A cofinal list of smaller cardinals indexed by the cofinality of the initial ordinal. -/
theorem cofinal_cardinal_layers (c : Cardinal.{u}) :
    ∃ d : c.ord.cof.ord.ToType → Cardinal.{u}, (∀ i, d i < c) ∧
      ∀ t < c, ∃ i, t ≤ d i := by
  obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := c.ord) rfl
  let d (i : c.ord.cof.ord.ToType) := (f i.toOrd).val.card
  refine ⟨d, fun i => Cardinal.lt_ord.mp (f i.toOrd).property, ?_⟩
  intro t ht
  let a : Set.Iio c.ord := ⟨t.ord, Cardinal.ord_lt_ord.mpr ht⟩
  obtain ⟨_, ⟨j, rfl⟩, h⟩ := hf.isCofinal_range a
  refine ⟨Ordinal.ToType.mk j, ?_⟩
  have hcard : t.ord.card ≤ (f j).val.card := Ordinal.card_le_card h
  simpa [d, Ordinal.ToType.toOrd] using hcard

/-- A union of fewer than the cofinality many small sets is still small,
including at singular cardinals. -/
theorem union_below_cofinality {V I : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c.ord.cof) (sets : I → Set V) (small : ∀ i, #(sets i) < c) :
    #(⋃ i, sets i) < c :=
  (Cardinal.mk_iUnion_le sets).trans_lt
    (Cardinal.mul_lt_of_lt inf (width.trans_le (Ordinal.cof_ord_le c))
      (Cardinal.iSup_lt_of_lt_cof_ord width small))

/-- Deleting fewer than c vertices leaves c vertices in an initially large set. -/
theorem large_after_deletion {V : Type u} (c : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (A U : Set V) (large : c ≤ #A) (small : #U < c) : c ≤ #(A \ U : Set V) := by
  by_contra! h
  exact (Cardinal.add_lt_of_lt inf h small).not_ge
    (large.trans (Cardinal.le_mk_sdiff_add_mk A U))

/-- If a large set is a union of fewer than c bounded-degree layers, some
layer has cardinality at least any prescribed smaller cardinal. -/
theorem large_layer_of_cover {V I : Type u} (c t : Cardinal.{u}) (inf : ℵ₀ ≤ c)
    (width : #I < c) (target : t < c) (A : Set V) (large : c ≤ #A)
    (parts : I → Set V) (cover : A ⊆ ⋃ i, parts i) : ∃ i, t ≤ #(parts i) := by
  by_contra! none
  have sup_bound : (⨆ i, #(parts i)) ≤ t := ciSup_le' (fun i => (none i).le)
  exact ((Cardinal.mk_iUnion_le parts).trans_lt
    (Cardinal.mul_lt_of_lt inf width (sup_bound.trans_lt target))).not_ge
    (large.trans (Cardinal.mk_le_mk_of_subset cover))

/-- At singular c, any c-sized family of points of individual degree below c
has a uniformly degree-bounded subfamily of any prescribed smaller size. -/
theorem bounded_degree_layer {V : Type u} (c t : Cardinal.{u}) (hc : c.IsSingular)
    (target : t < c) (A : Set V) (large : c ≤ #A) (degree : V → Cardinal.{u})
    (thin : ∀ x ∈ A, degree x < c) :
    ∃ (D : Cardinal.{u}) (B : Set V), D < c ∧ B ⊆ A ∧ t ≤ #B ∧ ∀ x ∈ B, degree x ≤ D := by
  obtain ⟨d, small, cofinal⟩ := cofinal_cardinal_layers c
  let parts (i : c.ord.cof.ord.ToType) : Set V := {x | x ∈ A ∧ degree x ≤ d i}
  have width : #c.ord.cof.ord.ToType < c := by simpa using hc.cof_ord_lt
  have cover : A ⊆ ⋃ i, parts i := by
    intro x hx
    obtain ⟨i, hi⟩ := cofinal (degree x) (thin x hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  obtain ⟨i, hi⟩ := large_layer_of_cover c t hc.aleph0_le width target A large parts cover
  exact ⟨d i, parts i, small i, fun _ h => h.1, hi, fun _ h => h.2⟩

end OrdinalRay



end SourceSingularCardinalLayers
section SourceBoundedFreeReservoir

/-! Free rows and deletion bounds for uniformly bounded set maps. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A full-size free row may be taken entirely inside any specified reservoir
of sufficient size when its cofinality is above the successor of the degree bound. -/
theorem free_row_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ m : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (cof : Order.succ μ < m.ord.cof) (A : Set V) (large : m ≤ #A)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ f : m.ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
      ∀ x y, x ≠ y → f y ∉ F (f x) := by
  let restricted (x : A) : Set A := Subtype.val ⁻¹' F x.val
  have thin (x : A) : #(restricted x) ≤ μ :=
    (Cardinal.mk_preimage_of_injective (Subtype.val : A → V) (F x.val) Subtype.val_injective).trans (small x.val)
  obtain ⟨B, size, apart⟩ := free_set_of_bounded_map μ m infinite large cof restricted thin
  obtain ⟨g⟩ := (Cardinal.le_def m.ord.ToType B).mp (by simpa using size)
  let f : m.ord.ToType ↪ V :=
    { toFun := fun x => (g x).val.val
      inj' := fun _ _ h => g.injective (Subtype.ext (Subtype.ext h)) }
  refine ⟨f, fun x => (g x).val.property, ?_⟩
  intro x y ne h
  apply apart _ (g x).property _ (g y).property _ h
  exact fun eq => ne (g.injective (Subtype.ext eq))

/-- The vertices of a short row and the images of all of them occupy less than κ. -/
theorem bounded_row_deletion_small {V X : Type} (μ κ : Cardinal.{0})
    (infinite : ℵ₀ ≤ μ) (degree : μ < κ) (short : #X < κ)
    (f : X → V) (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    #(⋃ x, insert (f x) (F (f x))) < κ := by
  have bound : (⨆ x, #(insert (f x) (F (f x)) : Set V)) ≤ μ :=
    ciSup_le' (fun x => Cardinal.mk_insert_le.trans
      (Cardinal.add_le_of_le infinite (small (f x)) (Cardinal.one_le_aleph0.trans infinite)))
  exact (Cardinal.mk_iUnion_le (fun x => insert (f x) (F (f x)))).trans_lt
    (Cardinal.mul_lt_of_lt (infinite.trans degree.le) short (bound.trans_lt degree))

end OrdinalRay



end SourceBoundedFreeReservoir
section SourceCountableForwardHull

/-! Countable forward closures for directed set mappings on a well-order. -/

namespace OrdinalRay

universe u

variable {V : Type u}

/-- The vertices reached in exactly a given number of steps. -/
def forwardLayer (F : V → Set V) (x : V) : ℕ → Set V
  | 0 => {x}
  | n + 1 => ⋃ y ∈ forwardLayer F x n, F y

/-- The vertices reachable by a finite sequence of steps, including the starting vertex. -/
def forwardHull (F : V → Set V) (x : V) : Set V := ⋃ n, forwardLayer F x n

theorem mem_forwardHull_self (F : V → Set V) (x : V) : x ∈ forwardHull F x :=
  Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x⟩

theorem forwardHull_step (F : V → Set V) {x y z : V}
    (hy : y ∈ forwardHull F x) (hz : z ∈ F y) : z ∈ forwardHull F x := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨n + 1, Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hn, hz⟩⟩⟩

theorem countable_forwardHull (F : V → Set V) (small : ∀ x, (F x).Countable)
    (x : V) : (forwardHull F x).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.countable_singleton x
  | succ n ih => exact ih.biUnion (fun y _ => small y)

variable [LinearOrder V] [WellFoundedLT V]

/-- The least starting vertex whose forward hull contains the given vertex. -/
noncomputable def forwardLeader (F : V → Set V) (x : V) : V :=
  wellFounded_lt.min {i | x ∈ forwardHull F i} ⟨x, mem_forwardHull_self F x⟩

theorem mem_forwardHull_leader (F : V → Set V) (x : V) :
    x ∈ forwardHull F (forwardLeader F x) :=
  wellFounded_lt.min_mem {i | x ∈ forwardHull F i} ⟨x, mem_forwardHull_self F x⟩

theorem forwardLeader_le_of_step (F : V → Set V) {x y : V} (h : y ∈ F x) :
    forwardLeader F y ≤ forwardLeader F x := by
  exact WellFoundedLT.min_le (s := {i | y ∈ forwardHull F i})
    (forwardHull_step F (mem_forwardHull_leader F x) h)

theorem countable_forwardLeader_fiber (F : V → Set V) (small : ∀ x, (F x).Countable)
    (i : V) : {x | forwardLeader F x = i}.Countable := by
  apply (countable_forwardHull F small i).mono
  intro x hx
  change forwardLeader F x = i at hx
  exact hx ▸ mem_forwardHull_leader F x

end OrdinalRay



end SourceCountableForwardHull
section SourceCountableMapColoring

/-! An uncountable palette suffices to color a countable-valued set mapping. -/

namespace OrdinalRay

universe u v

/-- A directed graph on a well-order with countable out-neighborhoods has a proper
coloring by an arbitrary uncountable palette together with a natural number.
The first coordinate separates distinct forward-hull leaders. The second
coordinate distinguishes vertices in a common (countable) leader fiber. -/
theorem color_countable_set_map {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (F : V → Set V) (small : ∀ x, (F x).Countable) (C : Type v) [Uncountable C] :
    ∃ color : V → C × ℕ, ∀ x y, x ≠ y → y ∈ F x → color x ≠ color y := by
  classical
  let leader := forwardLeader F
  let rel (y x : V) := leader y < leader x
  have wf : WellFounded rel := InvImage.wf leader wellFounded_lt
  let earlier (x : V) : Set V := {y | y ∈ F x ∧ rel y x}
  have chooseColor (x : V) (prev : ∀ y, rel y x → C) :
      ∃ c : C, ∀ y (hy : y ∈ earlier x), c ≠ prev y hy.2 := by
    have small' : (earlier x).Countable := (small x).mono (fun _ hy => hy.1)
    let : Countable (earlier x) := small'.to_subtype
    let used (y : earlier x) := prev y.val y.property.2
    have used_small := Set.countable_range used
    have some_unused : ∃ c : C, c ∉ Set.range used := by
      by_contra! full
      apply Set.not_countable_univ (α := C)
      exact used_small.mono (fun c _ => full c)
    obtain ⟨c, hc⟩ := some_unused
    exact ⟨c, fun y hy eq => hc ⟨⟨y, hy⟩, eq.symm⟩⟩
  have index_exists (i : V) : ∃ f : V → ℕ, Set.InjOn f {x | leader x = i} :=
    Set.countable_iff_exists_injOn.mp (countable_forwardLeader_fiber F small i)
  let index (i : V) := (index_exists i).choose
  let label (x : V) := index (leader x) x
  apply wellFounded_pair_coloring rel wf (fun x y => y ∈ F x) label
  · intro x y xy edge
    obtain lt | eq := lt_or_eq_of_le (forwardLeader_le_of_step F edge)
    · exact Or.inl lt
    · right
      intro same
      change leader y = leader x at eq
      change index (leader x) x = index (leader y) y at same
      rw [eq] at same
      exact xy ((index_exists (leader x)).choose_spec rfl eq same)
  · intro x prev
    obtain ⟨c, hc⟩ := chooseColor x prev
    exact ⟨c, fun y hy e => hc y ⟨e, hy⟩⟩

end OrdinalRay



end SourceCountableMapColoring
section SourceCountableMapFreeSet

/-! A full-size free subset for countable set mappings above cofinality omega one. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

universe u

/-- A countable-valued set mapping on a well-order admits a free subset of
cardinality at least κ whenever the cofinality of κ exceeds aleph one.
Fixed points of the mapping are allowed. -/
theorem free_set_of_countable_map {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (κ : Cardinal.{u}) (large : κ ≤ #V) (cof : ℵ₁ < κ.ord.cof)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  let C := (ℵ₁ : Cardinal.{u}).ord.ToType
  have sizeC : #C = ℵ₁ := by simp [C]
  let : Uncountable C := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [sizeC]
    exact Cardinal.aleph0_lt_aleph_one)
  obtain ⟨color, proper⟩ := color_countable_set_map F small C
  have palette : #(C × ℕ) = ℵ₁ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0, sizeC]
    exact Cardinal.mul_eq_left Cardinal.aleph0_lt_aleph_one.le Cardinal.aleph0_lt_aleph_one.le
      Cardinal.aleph0_ne_zero
  have inf : ℵ₀ ≤ κ := Cardinal.aleph0_lt_aleph_one.le.trans
    (cof.le.trans (Ordinal.cof_ord_le κ))
  obtain ⟨c, hc⟩ := Cardinal.infinite_pigeonhole_card color κ large inf (by rwa [palette])
  refine ⟨color ⁻¹' {c}, hc, ?_⟩
  intro x hx y hy xy edge
  change color x = c at hx
  change color y = c at hy
  exact proper x y xy edge (hx.trans hy.symm)

end OrdinalRay



end SourceCountableMapFreeSet
section SourceSingularFreeReservoir

/-! Full free rows and small outgoing neighborhoods for the singular recursion. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A full-size free row may be taken entirely inside any specified reservoir
of sufficient size when the row size has cofinality above aleph one. -/
theorem free_row_in_reservoir {V : Type} [LinearOrder V] [WellFoundedLT V]
    (m : Cardinal.{0}) (cof : ℵ₁ < m.ord.cof) (A : Set V) (large : m ≤ #A)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ f : m.ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
      ∀ x y, x ≠ y → f y ∉ F (f x) := by
  let restricted (x : A) : Set A := Subtype.val ⁻¹' F x.val
  have thin (x : A) : (restricted x).Countable := (small x.val).preimage Subtype.val_injective
  obtain ⟨B, size, apart⟩ := free_set_of_countable_map m large cof restricted thin
  obtain ⟨g⟩ := (Cardinal.le_def m.ord.ToType B).mp (by simpa using size)
  let f : m.ord.ToType ↪ V :=
    { toFun := fun x => (g x).val.val
      inj' := fun _ _ h => g.injective (Subtype.ext (Subtype.ext h)) }
  refine ⟨f, fun x => (g x).val.property, ?_⟩
  intro x y ne h
  apply apart _ (g x).property _ (g y).property _ h
  exact fun eq => ne (g.injective (Subtype.ext eq))

/-- A small row and all of its countable outgoing neighborhoods together still
have cardinal strictly below an uncountable target, without regularity. -/
theorem countable_row_deletion_small {V X : Type} (κ : Cardinal.{0}) (unc : ℵ₀ < κ)
    (short : #X < κ) (f : X → V) (F : V → Set V) (small : ∀ x, (F x).Countable) :
    #(⋃ x, insert (f x) (F (f x))) < κ := by
  have bound : (⨆ x, #(insert (f x) (F (f x)) : Set V)) ≤ ℵ₀ :=
    ciSup_le' (fun x => ((small (f x)).insert (f x)).le_aleph0)
  exact (Cardinal.mk_iUnion_le (fun x => insert (f x) (F (f x)))).trans_lt
    (Cardinal.mul_lt_of_lt unc.le short (bound.trans_lt unc))

end OrdinalRay



end SourceSingularFreeReservoir
section SourceSingularFreeRows

/-! Build disjoint free rows with all cross-row arrows running backwards. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- Select prescribed free rows at a singular or regular target cardinal.
Only the number of predecessors of an individual stage must be below the
target cofinality. Row sizes may vary without a common bound below the target. -/
theorem choose_rows_from_reservoirs {V I : Type} [LinearOrder I] [WellFoundedLT I]
    (κ : Cardinal.{0}) (infinite : ℵ₀ ≤ κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (F : V → Set V)
    (deletion : ∀ i (f : (m i).ord.ToType ↪ V), #(⋃ x, insert (f x) (F (f x))) < κ)
    (reservoir : ∀ i (A : Set V), m i ≤ #A →
      ∃ f : (m i).ord.ToType ↪ V, (∀ x, f x ∈ A) ∧
        ∀ x y, x ≠ y → f y ∉ F (f x)) :
    ∃ put : (Σ i : I, (m i).ord.ToType) ↪ V,
      (∀ i (x y : (m i).ord.ToType), x ≠ y → put ⟨i,y⟩ ∉ F (put ⟨i,x⟩)) ∧
      ∀ i j, i < j → ∀ (x : (m i).ord.ToType) (y : (m j).ord.ToType),
        put ⟨j,y⟩ ∉ F (put ⟨i,x⟩) := by
  classical
  let R (i : I) := (m i).ord.ToType
  let blocked (i : I) (f : R i ↪ V) : Set V := ⋃ x, insert (f x) (F (f x))
  have cost (i : I) (f : R i ↪ V) : #(blocked i f) < κ :=
    deletion i f
  let Good (i : I) (prev : ∀ j : I, j < i → R j ↪ V) (f : R i ↪ V) :=
    (∀ x y, x ≠ y → f y ∉ F (f x)) ∧ ∀ j h x, f x ∉ blocked j (prev j h)
  have next (i : I) (prev : ∀ j : I, j < i → R j ↪ V) : ∃ f, Good i prev f := by
    let U : Set V := ⋃ j : {k : I // k < i}, blocked j.val (prev j.val j.property)
    have removed : #U < κ := union_below_cofinality κ infinite (width i)
      (fun j : {k : I // k < i} => blocked j.val (prev j.val j.property))
      (fun j => cost j.val (prev j.val j.property))
    have remain := large_after_deletion κ infinite Set.univ U (by simpa using large) removed
    obtain ⟨f, inside, apart⟩ := reservoir i (Set.univ \ U) ((short i).le.trans remain)
    refine ⟨f, apart, ?_⟩
    intro j h x hit
    exact (inside x).2 (Set.mem_iUnion.mpr ⟨⟨j,h⟩, hit⟩)
  let pick (i : I) (prev : ∀ j : I, j < i → R j ↪ V) := (next i prev).choose
  let rows : ∀ i, R i ↪ V := wellFounded_lt.fix pick
  have eqn (i : I) : rows i = pick i (fun j _ => rows j) := WellFounded.fix_eq _ _ _
  have spec (i : I) : Good i (fun j _ => rows j) (rows i) :=
    (congrArg (Good i (fun j _ => rows j)) (eqn i)).mpr (next i (fun j _ => rows j)).choose_spec
  have different (i j : I) (h : i < j) (x : R i) (y : R j) : rows i x ≠ rows j y := by
    intro eq
    apply (spec j).2 i h y
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_insert_iff.mpr (Or.inl eq.symm)⟩
  let put : (Σ i : I, R i) ↪ V :=
    { toFun := fun p => rows p.1 p.2
      inj' := by
        rintro ⟨i,x⟩ ⟨j,y⟩ eq
        rcases lt_trichotomy i j with lt | same | gt
        · exact (different i j lt x y eq).elim
        · subst j
          exact congrArg (Sigma.mk i) ((rows i).injective eq)
        · exact (different j i gt y x eq.symm).elim }
  refine ⟨put, fun i => (spec i).1, ?_⟩
  intro i j h x y edge
  apply (spec j).2 i h y
  exact Set.mem_iUnion.mpr ⟨x, Set.mem_insert_of_mem _ edge⟩

/-- The countable-valued specialization of reservoir row selection. -/
theorem choose_free_rows {V I : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I]
    (κ : Cardinal.{0}) (unc : ℵ₀ < κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (rowCof : ∀ i, ℵ₁ < (m i).ord.cof)
    (F : V → Set V) (small : ∀ x, (F x).Countable) :
    ∃ put : (Σ i : I, (m i).ord.ToType) ↪ V,
      (∀ i (x y : (m i).ord.ToType), x ≠ y → put ⟨i,y⟩ ∉ F (put ⟨i,x⟩)) ∧
      ∀ i j, i < j → ∀ (x : (m i).ord.ToType) (y : (m j).ord.ToType),
        put ⟨j,y⟩ ∉ F (put ⟨i,x⟩) :=
  choose_rows_from_reservoirs κ unc.le large width m short F
    (fun i f => countable_row_deletion_small κ unc (by simpa using short i) f F small)
    (fun i A h => free_row_in_reservoir (m i) (rowCof i) A h F small)

end OrdinalRay



end SourceSingularFreeRows
section SourceSingularMappingBounds

/-! Countable-hit bounds for the singular step of Hajnal's free-set theorem.
The index of a column hit by an outgoing list entry is unique because all
previously divided rows have disjoint columns. -/

namespace OrdinalRay

universe u v w j

/-- A countable sequence of uniquely labeled hits is bounded in any order in
which every countable sequence is strictly bounded. -/
theorem bound_indexed_labels {J : Type j} {Z : Type u} (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c) (hits : J → Z → Prop)
    (unique : ∀ n z t, hits n z → hits n t → z = t) :
    ∃ c, ∀ n z, hits n z → r z c := by
  let : (p : Prop) → Decidable p := Classical.propDecidable
  let label (n : J) := if h : ∃ z, hits n z then Classical.choose h else base
  cases bound label with
  | intro c upper =>
    refine ⟨c, ?_⟩
    intro n z h
    have has : ∃ t, hits n t := ⟨z, h⟩
    have picked : label n = z := by
      dsimp only [label]
      rw [dite_eq_left has]
      exact unique n _ z (Classical.choose_spec has) h
    exact picked ▸ upper n

/-- The natural-number indexing specialization. -/
theorem bound_countably_many_labels {Z : Type u} (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c) (hits : Nat → Z → Prop)
    (unique : ∀ n z t, hits n z → hits n t → z = t) :
    ∃ c, ∀ n z, hits n z → r z c :=
  bound_indexed_labels r base bound hits unique

/-- A column decomposition of one row with a remembered cutoff. -/
structure HajnalColumns (Z : Type u) (X : Type v) where
  cutoff : Z
  put : Z → X → X
  inj : ∀ a b x y, put a x = put b y → a = b ∧ x = y

/-- Two descriptions of the same point in previously divided rows name the same column. -/
theorem previous_hit_label_unique {I : Type u} {Z : Type v} {R : I → Type w}
    {before : I → I → Prop} {i : I}
    (prev : ∀ j, before j i → HajnalColumns Z (R j))
    {j k : I} (hj : before j i) (hk : before k i) {a b : Z} {x : R j} {y : R k}
    (eq : (⟨j, (prev j hj).put a x⟩ : Sigma R) = ⟨k, (prev k hk).put b y⟩) : a = b := by
  have same : j = k := congrArg Sigma.fst eq
  cases same
  have inner : (prev j hj).put a x = (prev j hj).put b y := by
    cases Sigma.mk.inj eq with
    | intro _ h => exact eq_of_heq h
  exact ((prev j hj).inj a b x y inner).left

/-- All earlier columns reached by an enumerated outgoing row map at one vertex
lie below a single cutoff, even when the previous rows have different types. -/
theorem bound_indexed_hits_in_previous_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (r : Z → Z → Prop) (base : Z) (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (before : I → I → Prop) (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
    (out : J → Option (Sigma R)) :
    ∃ c, ∀ n j (h : before j i) z y,
      out n = some ⟨j, (prev j h).put z y⟩ → r z c := by
  let hits (n : J) (z : Z) :=
    ∃ j, ∃ h : before j i, ∃ y, out n = some ⟨j, (prev j h).put z y⟩
  have uniq (n : J) (a b : Z) (ha : hits n a) (hb : hits n b) : a = b := by
    cases ha with | intro j aj =>
      cases aj with | intro hj ay =>
        cases ay with | intro x ex =>
          cases hb with | intro k bk =>
            cases bk with | intro hk by' =>
              cases by' with | intro y ey =>
                exact previous_hit_label_unique prev hj hk (Option.some.inj (ex.symm.trans ey))
  cases bound_indexed_labels r base bound hits uniq with
  | intro c hc =>
    exact ⟨c, fun n j h z y e => hc n z ⟨j, h, y, e⟩⟩

/-- The natural-number indexing specialization. -/
theorem bound_hits_in_previous_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (r : Z → Z → Prop) (base : Z) (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (before : I → I → Prop) (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
    (out : Nat → Option (Sigma R)) :
    ∃ c, ∀ n j (h : before j i) z y,
      out n = some ⟨j, (prev j h).put z y⟩ → r z c :=
  bound_indexed_hits_in_previous_rows r base bound before i prev out

end OrdinalRay



end SourceSingularMappingBounds
section SourceSingularMappingDiagonal

/-! Simultaneous choice of a full subrow at singular cardinality.
This is the diagonal row argument in Hajnal's free-set theorem (1961).
The regular-cardinal pigeonhole and splitting inputs are stated explicitly. -/

namespace OrdinalRay

universe u v w j

/-- Divide each row into many full subrows so all its outgoing edges into
previous rows have column index strictly below one cutoff for the new row. -/
theorem separate_indexed_previous_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → J → Option (Sigma R)) :
    ∃ rows : ∀ i, HajnalColumns Z (R i), ∀ i j, before j i →
      ∀ z x t y n, out i ((rows i).put z x) n = some ⟨j, (rows j).put t y⟩ →
        r t (rows i).cutoff := by
  let Good (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j))
      (C : HajnalColumns Z (R i)) :=
    ∀ j (h : before j i) z x t y n,
      out i (C.put z x) n = some ⟨j, (prev j h).put t y⟩ → r t C.cutoff
  have next (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j)) :
      ∃ C : HajnalColumns Z (R i), Good i prev C := by
    let reach (x : R i) := bound_indexed_hits_in_previous_rows r base bound before i prev (out i x)
    let rank (x : R i) := Classical.choose (reach x)
    cases thin i rank with
    | intro C same =>
      refine ⟨C, ?_⟩
      intro j h z x t y n edge
      have e : r t (rank (C.put z x)) := Classical.choose_spec (reach (C.put z x)) n j h t y edge
      exact same z x ▸ e
  let pick (i : I) (prev : ∀ j, before j i → HajnalColumns Z (R j)) :=
    Classical.choose (next i prev)
  let rows : ∀ i, HajnalColumns Z (R i) := wf.fix pick
  have unfold_row (i : I) : rows i = pick i (fun j _ => rows j) := WellFounded.fix_eq _ _ _
  refine ⟨rows, ?_⟩
  intro i j h z x t y n edge
  have e : out i ((pick i (fun j _ => rows j)).put z x) n = some ⟨j, (rows j).put t y⟩ :=
    unfold_row i ▸ edge
  have b := Classical.choose_spec (next i (fun j _ => rows j)) j h z x t y n e
  exact (unfold_row i).symm ▸ b

/-- The natural-number indexing specialization. -/
theorem separate_previous_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (r : Z → Z → Prop) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → Nat → Option (Sigma R)) :
    ∃ rows : ∀ i, HajnalColumns Z (R i), ∀ i j, before j i →
      ∀ z x t y n, out i ((rows i).put z x) n = some ⟨j, (rows j).put t y⟩ →
        r t (rows i).cutoff :=
  separate_indexed_previous_rows before wf r base bound thin out

/-- Select one common column in every row. Within-row freedom and absence of
forward edges are preserved, and the diagonal cutoff excludes every backward
edge. The resulting selection retains an injection from every entire row. -/
theorem diagonal_indexed_free_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → J → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i, y⟩)
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j, y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ := by
  cases separate_indexed_previous_rows before wf r base bound thin out with
  | intro rows sep =>
    cases top (fun i => (rows i).cutoff) with
    | intro z high =>
      let keep (i : I) (x : R i) := (rows i).put z x
      have inj (i : I) (x y : R i) (e : keep i x = keep i y) : x = y :=
        ((rows i).inj z z x y e).right
      refine ⟨keep, inj, ?_⟩
      intro i j x y ne n e
      cases trich i j with
      | inl fw => exact forward i j fw (keep i x) (keep j y) n e
      | inr rest =>
        cases rest with
        | inl eq =>
          cases eq
          have diff : keep i x ≠ keep i y := fun h => ne (congrArg (Sigma.mk i) (inj i x y h))
          exact within i _ _ diff n e
        | inr back =>
          exact asymm _ _ (high i) (sep i j back z x z y n e)

/-- The natural-number indexing specialization. -/
theorem diagonal_free_rows {I : Type u} {Z : Type v} {R : I → Type w}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (out : ∀ i, R i → Nat → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i, y⟩)
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j, y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ :=
  diagonal_indexed_free_rows before wf trich r asymm base bound top thin out within forward

end OrdinalRay



end SourceSingularMappingDiagonal
section SourceSingularMappingCardinals

/-! Cardinal hypotheses for the diagonal row selection in Hajnal's free-set theorem. -/

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- Every family smaller than the cofinality of a linear order has a strict upper bound. -/
theorem strict_bound_of_small_domain {A Z : Type} [LinearOrder Z]
    (small : #A < Order.cof Z) (f : A → Z) : ∃ z, ∀ a, f a < z := by
  by_contra! none
  have cofinal : IsCofinal (Set.range f) := by
    intro z
    obtain ⟨a, ha⟩ := none z
    exact ⟨f a, ⟨a, rfl⟩, ha⟩
  exact small.not_ge ((Order.cof_le cofinal).trans Cardinal.mk_range_le)

/-- Choose a full color class, then divide it into as many full subrows as there
are colors. Both operations preserve the cardinality of the original row. -/
theorem full_monochromatic_columns {X Z : Type} (inf : ℵ₀ ≤ #X)
    (small : #Z < (#X).ord.cof) (rank : X → Z) :
    ∃ C : HajnalColumns Z X, ∀ z x, rank (C.put z x) = C.cutoff := by
  obtain ⟨c, size⟩ := Cardinal.infinite_pigeonhole rank inf small
  let A := rank ⁻¹' {c}
  have fit : #(Z × X) ≤ #A := by
    change #(Z × X) ≤ #(rank ⁻¹' {c})
    rw [size, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_le_of_le inf (small.le.trans (Ordinal.cof_ord_le _)) le_rfl
  obtain ⟨e⟩ := (Cardinal.le_def (Z × X) A).mp fit
  let C : HajnalColumns Z X :=
    { cutoff := c
      put := fun z x => (e (z,x)).val
      inj := by
        intro a b x y h
        have eq := e.injective (Subtype.ext h)
        exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩ }
  exact ⟨C, fun z x => (e (z,x)).property⟩

/-- If the number of rows and countably many hits fit below the cofinality
of the cutoff order, and the cardinal of that order fits below each row's
cofinality, a simultaneous full subrow survives all directed edges. -/
theorem cardinal_diagonal_free_rows {I Z : Type} {R : I → Type}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder Z] [Nonempty Z]
    (few_rows : #I < Order.cof Z) (few_hits : ℵ₀ < Order.cof Z)
    (inf : ∀ i, ℵ₀ ≤ #(R i)) (wide : ∀ i, #Z < (#(R i)).ord.cof)
    (out : ∀ i, R i → ℕ → Option (Sigma R))
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out i x n ≠ some ⟨i,y⟩)
    (forward : ∀ i j, i < j → ∀ (x : R i) (y : R j) n, out i x n ≠ some ⟨j,y⟩) :
    ∃ retain : ∀ i, R i → R i,
      (∀ i x y, retain i x = retain i y → x = y) ∧
      ∀ i j (x : R i) (y : R j), (⟨i,x⟩ : Sigma R) ≠ ⟨j,y⟩ →
        ∀ n, out i (retain i x) n ≠ some ⟨j, retain j y⟩ := by
  exact diagonal_free_rows (fun i j : I => i < j) wellFounded_lt lt_trichotomy
    (fun a b : Z => a < b) (fun _ _ => lt_asymm) (Classical.choice inferInstance)
    (strict_bound_of_small_domain (by simpa using few_hits))
    (strict_bound_of_small_domain few_rows)
    (fun i => full_monochromatic_columns (inf i) (wide i)) out within forward

end OrdinalRay



end SourceSingularMappingCardinals
section SourceSingularMappingTransport

/-! Restriction to disjoint rows and transport back to the original set mapping. -/

namespace OrdinalRay

universe u v w t j

/-- Restrict one entry of an enumerated set map to the image of an injection. -/
noncomputable def restrictEntry {V : Type u} {W : Type v} (e : W → V) (a : Option V) :
    Option W :=
  @dite (Option W) (∃ y, a = some (e y)) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

theorem restrictEntry_eq_some_iff {V : Type u} {W : Type v} (e : W → V)
    (inj : ∀ x y, e x = e y → x = y) (a : Option V) (y : W) :
    restrictEntry e a = some y ↔ a = some (e y) := by
  refine ⟨?_, ?_⟩
  · intro h
    cases Classical.em (∃ z, a = some (e z)) with
    | inl found =>
      have eq : Classical.choose found = y := by
        unfold restrictEntry at h
        rw [dite_eq_left found] at h
        exact Option.some.inj h
      exact eq ▸ Classical.choose_spec found
    | inr none =>
      unfold restrictEntry at h
      rw [dite_eq_right none] at h
      cases h
  · intro h
    have found : ∃ z, a = some (e z) := ⟨y,h⟩
    unfold restrictEntry
    rw [dite_eq_left found]
    exact congrArg some (inj _ _ (Option.some.inj ((Classical.choose_spec found).symm.trans h)))

/-- Put the retained full rows back into the ambient vertex set. It suffices
that the initial rows are disjoint and internally free and that edges from
earlier rows cannot hit later rows. Edges to vertices outside the rows can be arbitrary. -/
theorem free_union_of_indexed_rows {J : Type j} {I : Type u} {Z : Type v} {R : I → Type w} {V : Type t}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : J → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (put : Sigma R → V) (inj : ∀ x y, put x = put y → x = y)
    (out : V → J → Option V)
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out (put ⟨i,x⟩) n ≠ some (put ⟨i,y⟩))
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n,
      out (put ⟨i,x⟩) n ≠ some (put ⟨j,y⟩)) :
    ∃ keep : Sigma R → V, (∀ a b, keep a = keep b → a = b) ∧
      ∀ a b, a ≠ b → ∀ n, out (keep a) n ≠ some (keep b) := by
  let restricted (i : I) (x : R i) (n : J) := restrictEntry put (out (put ⟨i,x⟩) n)
  have sameRow (i : I) (x y : R i) (ne : x ≠ y) (n : J) :
      restricted i x n ≠ some ⟨i,y⟩ :=
    fun h => within i x y ne n ((restrictEntry_eq_some_iff put inj _ _).mp h)
  have later (i j : I) (h : before i j) (x : R i) (y : R j) (n : J) :
      restricted i x n ≠ some ⟨j,y⟩ :=
    fun e => forward i j h x y n ((restrictEntry_eq_some_iff put inj _ _).mp e)
  cases diagonal_indexed_free_rows before wf trich r asymm base bound top thin restricted sameRow later with
  | intro retain data =>
    let g (p : Sigma R) : Sigma R := ⟨p.fst, retain p.fst p.snd⟩
    have one (a b : Sigma R) (eq : g a = g b) : a = b := by
      cases a with | mk i x =>
        cases b with | mk j y =>
          have ij : i = j := congrArg Sigma.fst eq
          cases ij
          have inner : retain i x = retain i y := eq_of_heq (Sigma.mk.inj eq).right
          exact congrArg (Sigma.mk i) (data.left i x y inner)
    refine ⟨fun a => put (g a), fun a b h => one a b (inj _ _ h), ?_⟩
    intro a b ne n h
    cases a with | mk i x =>
      cases b with | mk j y =>
        exact data.right i j x y ne n ((restrictEntry_eq_some_iff put inj _ _).mpr h)

/-- The natural-number indexing specialization. -/
theorem free_union_of_disjoint_rows {I : Type u} {Z : Type v} {R : I → Type w} {V : Type t}
    (before : I → I → Prop) (wf : WellFounded before)
    (trich : ∀ i j, before i j ∨ i = j ∨ before j i)
    (r : Z → Z → Prop) (asymm : ∀ a b, r a b → ¬ r b a) (base : Z)
    (bound : ∀ f : Nat → Z, ∃ c, ∀ n, r (f n) c)
    (top : ∀ f : I → Z, ∃ z, ∀ i, r (f i) z)
    (thin : ∀ i (rank : R i → Z), ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff)
    (put : Sigma R → V) (inj : ∀ x y, put x = put y → x = y)
    (out : V → Nat → Option V)
    (within : ∀ i (x y : R i), x ≠ y → ∀ n, out (put ⟨i,x⟩) n ≠ some (put ⟨i,y⟩))
    (forward : ∀ i j, before i j → ∀ (x : R i) (y : R j) n,
      out (put ⟨i,x⟩) n ≠ some (put ⟨j,y⟩)) :
    ∃ keep : Sigma R → V, (∀ a b, keep a = keep b → a = b) ∧
      ∀ a b, a ≠ b → ∀ n, out (keep a) n ≠ some (keep b) :=
  free_union_of_indexed_rows before wf trich r asymm base bound top thin put inj out within forward

end OrdinalRay



end SourceSingularMappingTransport
section SourceBoundedFreeUnion

/-! Assemble a full free subset from a cofinal family of bounded-degree rows. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A family of small regular-width rows whose sum reaches κ and whose
cofinalities accommodate one intermediate cutoff order yields a full free set. -/
theorem free_set_from_bounded_rows {V I Z : Type} [LinearOrder V] [WellFoundedLT V]
    [LinearOrder I] [WellFoundedLT I] [LinearOrder Z] [Nonempty Z]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (degree : μ < κ) (large : κ ≤ #V)
    (width : ∀ i : I, #({j : I // j < i}) < κ.ord.cof)
    (fewRows : #I < Order.cof Z) (fewHits : μ < Order.cof Z)
    (m : I → Cardinal.{0}) (short : ∀ i, m i < κ)
    (cofRows : ∀ i, Order.succ μ < (m i).ord.cof)
    (wide : ∀ i, #Z < (m i).ord.cof) (total : κ ≤ #(Σ i : I, (m i).ord.ToType))
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  let R (i : I) := (m i).ord.ToType
  obtain ⟨put, within, forward⟩ := choose_rows_from_reservoirs κ (infinite.trans degree.le) large width m short F
    (fun i f => bounded_row_deletion_small μ κ infinite degree (by simpa using short i) f F small)
    (fun i A h => free_row_of_bounded_map μ (m i) infinite (cofRows i) A h F small)
  let J := μ.ord.ToType
  have cardJ : #J = μ := by simp [J]
  let e (x : V) : F x ↪ J := ((Cardinal.le_def (F x) J).mp (by rw [cardJ]; exact small x)).some
  obtain ⟨out, enum⟩ := enumerate_injected_successors (fun x y => y ∈ F x)
    (fun x y => e x y) (fun x _ _ eq => (e x).injective eq)
  have thin (i : I) (rank : R i → Z) : ∃ C : HajnalColumns Z (R i),
      ∀ z x, rank (C.put z x) = C.cutoff := by
    apply full_monochromatic_columns _ _ rank
    · have h := (infinite.trans (Order.le_succ μ)).trans ((cofRows i).le.trans (Ordinal.cof_ord_le _))
      simpa [R] using h
    · simpa [R] using wide i
  obtain ⟨keep, inj, free⟩ := free_union_of_indexed_rows
    (fun i j : I => i < j) wellFounded_lt lt_trichotomy (fun a b : Z => a < b)
    (fun _ _ => lt_asymm) (Classical.choice inferInstance)
    (strict_bound_of_small_domain (A := J) (Z := Z) (by rwa [cardJ]))
    (strict_bound_of_small_domain fewRows) thin put (fun _ _ h => put.injective h) out
    (fun i x y ne n hits => within i x y ne ((enum _ _).mpr ⟨n,hits⟩))
    (fun i j ij x y n hits => forward i j ij x y ((enum _ _).mpr ⟨n,hits⟩))
  refine ⟨Set.range keep, ?_, ?_⟩
  · rw [Cardinal.mk_range_eq keep (fun {_ _} h => inj _ _ h)]
    exact total
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne edge
    obtain ⟨n, hn⟩ := (enum _ _).mp edge
    exact free a b (fun eq => ne (congrArg keep eq)) n hn

end OrdinalRay



end SourceBoundedFreeUnion
section SourceHajnalBoundedFreeSet

/-! Hajnal's free-set theorem for locally μ-bounded set maps at every cardinal κ > μ⁺.
The singular case constructs cofinally many regular-sized free rows, then uses
one intermediate regular cardinal to thin them simultaneously. -/

namespace OrdinalRay

open Set Cardinal Ordinal
open scoped Cardinal

/-- A singular target may have cofinality smaller than the local degree bound. -/
theorem singular_free_set_of_bounded_map {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (sing : κ.IsSingular) (big : Order.succ μ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  classical
  obtain ⟨d, below, cofinal⟩ := cofinal_cardinal_layers κ
  let I := κ.ord.cof.ord.ToType
  let cutBase := max κ.ord.cof (Order.succ μ)
  let cutCard := Order.succ cutBase
  have omegaBase : ℵ₀ ≤ cutBase := (infinite.trans (Order.le_succ μ)).trans (le_max_right _ _)
  have cutRegular : cutCard.IsRegular := Cardinal.isRegular_succ omegaBase
  have cutSmall : cutCard < κ := sing.isSuccLimit.succ_lt (max_lt sing.cof_ord_lt big)
  have cofCut : κ.ord.cof < cutCard := (le_max_left _ _).trans_lt (Order.lt_succ cutBase)
  have succCut : Order.succ μ < cutCard := (le_max_right _ _).trans_lt (Order.lt_succ cutBase)
  let Z := cutCard.ord.ToType
  have cardZ : #Z = cutCard := by simp [Z]
  have cofZ : Order.cof Z = cutCard := (Ordinal.cof_toType cutCard.ord).trans cutRegular.cof_ord
  let : Nonempty Z := Cardinal.mk_ne_zero_iff.mp (by rw [cardZ]; exact cutRegular.ne_zero)
  let m (i : I) := Order.succ (max (d i) cutCard)
  have mreg (i : I) : (m i).IsRegular :=
    Cardinal.isRegular_succ (cutRegular.aleph0_le.trans (le_max_right _ _))
  have mlower (i : I) : cutCard < m i := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have msmall (i : I) : m i < κ := sing.isSuccLimit.succ_lt (max_lt (below i) cutSmall)
  have width (i : I) : #({j : I // j < i}) < κ.ord.cof := by
    have h := Cardinal.mk_Iio_lt i
      (by change (#κ.ord.cof.ord.ToType).ord = typeLT κ.ord.cof.ord.ToType; simp)
    change #(Set.Iio i) < κ.ord.cof
    simpa only [I, Cardinal.mk_toType, Cardinal.card_ord] using h
  let R (i : I) := (m i).ord.ToType
  have total : κ ≤ #(Σ i : I, R i) := by
    by_contra! short
    obtain ⟨i, hi⟩ := cofinal (Order.succ (#(Σ j : I, R j))) (sing.isSuccLimit.succ_lt short)
    have ini : Function.Injective (Sigma.mk i : R i → Sigma R) := by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj h).2
    have row : m i ≤ #(Sigma R) := by
      have hcard : #(R i) = m i := by simp only [R, Cardinal.mk_toType, Cardinal.card_ord]
      exact hcard.ge.trans (Cardinal.mk_le_of_injective ini)
    exact (Order.lt_succ (#(Sigma R))).not_ge
      (hi.trans ((le_max_left _ _).trans ((Order.le_succ _).trans row)))
  apply free_set_from_bounded_rows (I := I) (Z := Z) μ κ infinite
    ((Order.lt_succ μ).trans big) large width _ _ m msmall _ _ total F small
  · rw [cofZ]
    simpa [I] using cofCut
  · rw [cofZ]
    exact (Order.lt_succ μ).trans succCut
  · intro i
    rw [(mreg i).cof_ord]
    exact succCut.trans (mlower i)
  · intro i
    rw [cardZ, (mreg i).cof_ord]
    exact mlower i

/-- Every set mapping with local degree at most μ on a well-order of size at least κ
has a free set of size at least κ, provided μ is infinite and μ⁺ < κ. -/
theorem hajnal_free_set_bounded {V : Type} [LinearOrder V] [WellFoundedLT V]
    (μ κ : Cardinal.{0}) (infinite : ℵ₀ ≤ μ) (big : Order.succ μ < κ) (large : κ ≤ #V)
    (F : V → Set V) (small : ∀ x, #(F x) ≤ μ) :
    ∃ A : Set V, κ ≤ #A ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  rcases Cardinal.isRegular_or_isSingular (infinite.trans ((Order.le_succ μ).trans big.le)) with reg | sing
  · exact free_set_of_bounded_map μ κ infinite large (by rw [reg.cof_ord]; exact big) F small
  · exact singular_free_set_of_bounded_map μ κ infinite sing big large F small

end OrdinalRay



end SourceHajnalBoundedFreeSet
section SourceFinitelyEnumeratedColoring

/-! Countable colorings of arbitrary locally finite-valued directed maps. -/

namespace OrdinalRay

universe u

/-- A finite prefix of a natural-valued sequence has a strict numerical upper bound. -/
theorem bounded_nat_prefix (g : Nat → Nat) (n : Nat) :
    ∃ c, ∀ i, i < n → g i < c := by
  induction n with
  | zero => exact ⟨0, fun i h => (Nat.not_lt_zero i h).elim⟩
  | succ n ih =>
    cases ih with
    | intro b earlier =>
      refine ⟨b + (g n + 1), ?_⟩
      intro i hi
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl h => exact Nat.lt_of_lt_of_le (earlier i h) (Nat.le_add_right _ _)
      | inr h =>
        cases h
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_left _ _)

/-- The degree bound may depend on the vertex. Finite successor lists on any
well-order admit a proper coloring by a natural number and a finite list of naturals. -/
theorem color_finitely_enumerated_map {V : Type u}
    (r : V → V → Prop) (wf : WellFounded r)
    (trich : ∀ x y, r x y ∨ x = y ∨ r y x)
    (minimum : ∀ P : V → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x)
    (out : V → List V) :
    ∃ color : V → Nat × List Nat, ∀ x y, x ≠ y → y ∈ out x → color x ≠ color y := by
  let step (x : V) (n : Nat) : Option V := (out x)[n]?
  have avoid (x : V) (g : Nat → Nat) :
      ∃ c : Nat, ∀ n, (∃ y, step x n = some y) → c ≠ g n := by
    cases bounded_nat_prefix g (out x).length with
    | intro c upper =>
      refine ⟨c, ?_⟩
      intro n hit
      cases hit with
      | intro y hy =>
        have valid : n < (out x).length := (List.getElem?_eq_some_iff.mp hy).choose
        exact Nat.ne_of_gt (upper n valid)
  cases color_indexed_map_local_palette r wf trich minimum step 0 avoid with
  | intro color proper =>
    exact ⟨color, fun x y ne hy => proper x y ne (List.getElem?_of_mem hy)⟩

end OrdinalRay


end SourceFinitelyEnumeratedColoring
section SourceRaylessColorComponents

namespace OrdinalRay

open SimpleGraph Set

/-- A coloring of the induced subgraph, written on the ambient vertex
type so that disjoint components can be colored with the same palette. -/
def NatColorableOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ c : V → ℕ, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

/-- A set with an edge across each nontrivial cut. -/
def ConnectedCutsOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ A : Set V, A ⊆ S → A.Nonempty → (S \ A).Nonempty →
    ∃ u ∈ A, ∃ v ∈ S \ A, G.Adj u v

/-- A walk between opposite sides of a cut crosses the cut. -/
theorem reachable_crosses_cut {V W : Type} (G : SimpleGraph V) (f : V → W) (A : Set W)
    {u v : V} (path : G.Reachable u v) (inside : f u ∈ A) (outside : f v ∉ A) :
    ∃ x y : V, f x ∈ A ∧ f y ∉ A ∧ G.Adj x y := by
  classical
  by_contra! closed
  have reach := (G.reachable_iff_reflTransGen u v).mp path
  apply outside
  clear path outside
  induction reach with
  | refl => exact inside
  | tail h adj ih =>
    by_contra no
    exact closed _ _ ih no adj

/-- A failure of countable colorability occurs in one connected
component of the induced graph, closed under taking neighbors inside S. -/
theorem bad_component_of_not_natColorable {V : Type} (G : SimpleGraph V) (S : Set V)
    (bad : ¬ NatColorableOn G S) :
    ∃ T : Set V, T ⊆ S ∧ T.Nonempty ∧ ConnectedCutsOn G T ∧ ¬ NatColorableOn G T ∧
      ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
  classical
  let H := G.induce S
  let part (k : H.ConnectedComponent) : Set V := (Subtype.val : S → V) '' k.supp
  have someBad : ∃ k : H.ConnectedComponent, ¬ NatColorableOn G (part k) := by
    by_contra! good
    choose col proper using good
    let color (x : V) := if hx : x ∈ S then col (H.connectedComponentMk ⟨x,hx⟩) x else 0
    apply bad
    refine ⟨color,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have e : H.Adj a b := edge
    have same : H.connectedComponentMk a = H.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj e
    have ax : x ∈ part (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ part (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    simpa [color,hx,hy,← same,a,b] using
      (proper (H.connectedComponentMk a) x ax y by' edge)
  obtain ⟨k,hk⟩ := someBad
  have sub : part k ⊆ S := fun _ h => by
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  obtain ⟨a,ha⟩ := k.nonempty_supp
  refine ⟨part k,sub,⟨a.val,a,ha,rfl⟩,?_,hk,?_⟩
  · intro A incl ⟨x,hx⟩ ⟨y,hy,ny⟩
    obtain ⟨xx,hxx,ex⟩ := incl hx
    obtain ⟨yy,hyy,ey⟩ := hy
    let f (z : k) : V := z.val.val
    let u : k := ⟨xx,hxx⟩
    let v : k := ⟨yy,hyy⟩
    have hu : f u ∈ A := by change xx.val ∈ A; rwa [ex]
    have hv : f v ∉ A := by change yy.val ∉ A; rwa [ey]
    obtain ⟨p,q,hp,hq,edge⟩ := reachable_crosses_cut k.toSimpleGraph f A
      ((SimpleGraph.ConnectedComponent.connected_toSimpleGraph k).preconnected u v) hu hv
    exact ⟨f p,hp,f q,⟨⟨q.val,q.property,rfl⟩,hq⟩,edge⟩
  · rintro x ⟨v,hv,rfl⟩ y hy adj
    let w : S := ⟨y,hy⟩
    have e : H.Adj v w := adj
    exact ⟨w,k.mem_supp_of_adj_mem_supp hv e,rfl⟩

/-- Giving a deleted vertex the new color zero extends an existing
natural-number coloring of its complement. -/
theorem natColorableOn_of_delete {V : Type} (G : SimpleGraph V) (S : Set V) (r : V)
    (good : NatColorableOn G (S \ {r})) : NatColorableOn G S := by
  classical
  obtain ⟨c,proper⟩ := good
  refine ⟨fun x => if x = r then 0 else c x + 1,?_⟩
  intro x hx y hy edge
  by_cases a : x = r <;> by_cases b : y = r
  · exact (edge.ne (a.trans b.symm)).elim
  · simp [a,b]
  · simp [a,b]
  · simpa [a,b] using proper x ⟨hx,a⟩ y ⟨hy,b⟩ edge

end OrdinalRay



end SourceRaylessColorComponents
section SourceRay

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay



end SourceRay
section SourceRaylessComponentInduction

namespace OrdinalRay

open Set SimpleGraph

/-- The vertices of an induced connected component, as an ambient set. -/
def inducedComponentSet {V : Type} (G : SimpleGraph V) (S : Set V)
    (k : (G.induce S).ConnectedComponent) : Set V := (Subtype.val : S → V) '' k.supp

/-- Induced components are closed under neighbors in the original region
and have an edge across each of their nontrivial cuts. -/
theorem inducedComponentSet_properties {V : Type} (G : SimpleGraph V) (S : Set V)
    (k : (G.induce S).ConnectedComponent) :
    inducedComponentSet G S k ⊆ S ∧ (inducedComponentSet G S k).Nonempty ∧
    ConnectedCutsOn G (inducedComponentSet G S k) ∧
    ∀ x ∈ inducedComponentSet G S k, ∀ y ∈ S, G.Adj x y → y ∈ inducedComponentSet G S k := by
  classical
  let H := G.induce S
  let part := inducedComponentSet G S
  have sub : part k ⊆ S := fun _ h => by
    obtain ⟨a,_,rfl⟩ := h
    exact a.property
  obtain ⟨a,ha⟩ := k.nonempty_supp
  refine ⟨sub,⟨a.val,a,ha,rfl⟩,?_,?_⟩
  · intro A incl ⟨x,hx⟩ ⟨y,hy,ny⟩
    obtain ⟨xx,hxx,ex⟩ := incl hx
    obtain ⟨yy,hyy,ey⟩ := hy
    let f (z : k) : V := z.val.val
    let u : k := ⟨xx,hxx⟩
    let v : k := ⟨yy,hyy⟩
    have hu : f u ∈ A := by change xx.val ∈ A; rwa [ex]
    have hv : f v ∉ A := by change yy.val ∉ A; rwa [ey]
    obtain ⟨p,q,hp,hq,edge⟩ := reachable_crosses_cut k.toSimpleGraph f A
      ((SimpleGraph.ConnectedComponent.connected_toSimpleGraph k).preconnected u v) hu hv
    exact ⟨f p,hp,f q,⟨⟨q.val,q.property,rfl⟩,hq⟩,edge⟩
  · rintro x ⟨v,hv,rfl⟩ y hy adj
    let w : S := ⟨y,hy⟩
    have e : H.Adj v w := adj
    exact ⟨w,k.mem_supp_of_adj_mem_supp hv e,rfl⟩

/-- A property can be assembled independently on the components of a set. -/
def ClosedUnderComponents {V : Type} (G : SimpleGraph V) (P : Set V → Prop) : Prop :=
  ∀ S : Set V, (∀ k : (G.induce S).ConnectedComponent, P (inducedComponentSet G S k)) → P S

private theorem component_failure {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (S : Set V) (bad : ¬ P S) :
    ∃ T : Set V, T ⊆ S ∧ T.Nonempty ∧ ConnectedCutsOn G T ∧ ¬ P T ∧
      ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T := by
  classical
  obtain ⟨k,hk⟩ := not_forall.mp (fun all => bad (components S all))
  obtain ⟨hs,hn,hc,he⟩ := inducedComponentSet_properties G S k
  exact ⟨_,hs,hn,hc,hk,he⟩

private structure InductionRegion {V : Type} (G : SimpleGraph V) (P : Set V → Prop) where
  carrier : Set V
  root : V
  mem : root ∈ carrier
  cuts : ConnectedCutsOn G carrier
  bad : ¬ P carrier

private theorem nextInductionRegion {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S)
    (s : InductionRegion G P) :
    ∃ t : InductionRegion G P, t.carrier ⊆ s.carrier ∧ s.root ∉ t.carrier ∧ G.Adj s.root t.root := by
  classical
  let U := s.carrier \ {s.root}
  have bad : ¬ P U := fun good => s.bad (restore _ _ good)
  obtain ⟨T,sub,nonempty,connected,stillBad,closed⟩ := component_failure G P components U bad
  have subS : T ⊆ s.carrier := fun x hx => (sub hx).1
  have outside : s.root ∉ T := fun h => (sub h).2 rfl
  obtain ⟨y,hy,z,⟨hz,zo⟩,edge⟩ := s.cuts T subS nonempty ⟨s.root,s.mem,outside⟩
  have eq : z = s.root := by
    by_contra ne
    exact zo (closed y hy z ⟨hz,ne⟩ edge)
  exact ⟨⟨T,y,hy,connected,stillBad⟩,subS,outside,eq ▸ edge.symm⟩

/-- Every failure of a property closed under component assembly and restoration of one vertex gives an infinite ray in the ambient graph. -/
theorem hasRay_of_component_induction_failure {V : Type} (G : SimpleGraph V) (P : Set V → Prop)
    (components : ClosedUnderComponents G P) (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S)
    (U : Set V) (bad : ¬ P U) : HasRay G := by
  classical
  obtain ⟨S,_,⟨r,hr⟩,connected,regionBad,_⟩ := component_failure G P components U bad
  let initial : InductionRegion G P := ⟨S,r,hr,connected,regionBad⟩
  let next (s : InductionRegion G P) := (nextInductionRegion G P components restore s).choose
  let seq : ℕ → InductionRegion G P := fun n => next^[n] initial
  have succ (n : ℕ) : seq (n+1) = next (seq n) := Function.iterate_succ_apply' _ _ _
  have step (n : ℕ) : (seq (n+1)).carrier ⊆ (seq n).carrier ∧
      (seq n).root ∉ (seq (n+1)).carrier ∧ G.Adj (seq n).root (seq (n+1)).root := by
    rw [succ]
    exact (nextInductionRegion G P components restore (seq n)).choose_spec
  have nested : Antitone (fun n => (seq n).carrier) := antitone_nat_of_succ_le (fun n => (step n).1)
  have distinct (m n : ℕ) (lt : m < n) : (seq m).root ≠ (seq n).root := by
    intro eq
    apply (step m).2.1
    rw [eq]
    exact nested (show m+1 ≤ n from lt) (seq n).mem
  refine ⟨fun n => (seq n).root,?_,fun n => (step n).2.2⟩
  intro m n eq
  exact le_antisymm (le_of_not_gt (fun gt => distinct n m gt eq.symm))
    (le_of_not_gt (fun lt => distinct m n lt eq))

/-- Structural induction on every subset of an arbitrary rayless graph.
The cases are a single restored vertex and the union of connected components. -/
theorem rayless_component_induction {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (P : Set V → Prop) (components : ClosedUnderComponents G P)
    (restore : ∀ (S : Set V) (v : V), P (S \ {v}) → P S) (S : Set V) : P S := by
  by_contra bad
  exact rayless (hasRay_of_component_induction_failure G P components restore S bad)

end OrdinalRay



end SourceRaylessComponentInduction
section SourceRaylessEdgeLists

namespace OrdinalRay

open Set SimpleGraph

/-- An edge of a rayless graph belongs to a finite list at one of its endpoints.
This proof pastes finite lists over components. Restoring a vertex adds one name
to each previously constructed list. -/
theorem finite_edge_lists_of_rayless {V : Type} (G : SimpleGraph V) (rayless : ¬ HasRay G) :
    ∃ F : V → Finset V, ∀ x y, G.Adj x y → y ∈ F x ∨ x ∈ F y := by
  classical
  let P (S : Set V) := ∃ F : V → Finset V,
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → y ∈ F x ∨ x ∈ F y
  have components : ClosedUnderComponents G P := by
    intro S good
    choose F cover using good
    let H := G.induce S
    let f (x : V) := if hx : x ∈ S then F (H.connectedComponentMk ⟨x,hx⟩) x else ∅
    refine ⟨f,?_⟩
    intro x hx y hy edge
    let a : S := ⟨x,hx⟩
    let b : S := ⟨y,hy⟩
    have same := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show H.Adj a b from edge)
    have ax : x ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨a,rfl,rfl⟩
    have by' : y ∈ inducedComponentSet G S (H.connectedComponentMk a) := ⟨b,same.symm,rfl⟩
    have fx : f x = F (H.connectedComponentMk a) x := by simp [f,hx,a]
    have fy : f y = F (H.connectedComponentMk b) y := by simp [f,hy,b]
    rw [fx,fy,← same]
    exact cover (H.connectedComponentMk a) x ax y by' edge
  have restore (S : Set V) (v : V) (ih : P (S \ {v})) : P S := by
    obtain ⟨F,cover⟩ := ih
    refine ⟨fun x => insert v (F x),?_⟩
    intro x hx y hy edge
    by_cases xv : x = v
    · exact Or.inr (by simp [xv])
    by_cases yv : y = v
    · exact Or.inl (by simp [yv])
    exact (cover x ⟨hx,xv⟩ y ⟨hy,yv⟩ edge).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem
  obtain ⟨F,cover⟩ := rayless_component_induction G rayless P components restore Set.univ
  exact ⟨F,fun x y => cover x trivial y trivial⟩

end OrdinalRay



end SourceRaylessEdgeLists
namespace OrdinalRay

open SimpleGraph

/-- A chain of finite simple path segments on mutually disjoint vertex
sets can be concatenated to a ray. Every segment includes its endpoints;
a segment containing just one vertex is allowed. -/
theorem hasRay_of_path_segments {V : Type} (G : SimpleGraph V)
    (last : ℕ → ℕ) (point : ℕ → ℕ → V)
    (unique : ∀ i j a b, a ≤ last i → b ≤ last j →
      point i a = point j b → i = j ∧ a = b)
    (inside : ∀ n k, k < last n → G.Adj (point n k) (point n (k+1)))
    (cross : ∀ n, G.Adj (point n (last n)) (point (n+1) 0)) : HasRay G := by
  let step (p : ℕ × ℕ) := if p.2 < last p.1 then (p.1,p.2+1) else (p.1+1,0)
  let loc : ℕ → ℕ × ℕ := Nat.rec (0,0) (fun _ p => step p)
  have next (n : ℕ) : loc (n+1) = step (loc n) := rfl
  have bound (n : ℕ) : (loc n).2 ≤ last (loc n).1 := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n _ =>
      rw [next]
      unfold step
      split
      · exact Nat.succ_le_of_lt ‹_›
      · exact Nat.zero_le _
  have increasing : StrictMono (fun n => toLex (loc n)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change Prod.Lex (· < ·) (· < ·) (loc n) (loc (n+1))
    rw [next]
    generalize loc n = p
    obtain ⟨a,b⟩ := p
    dsimp [step]
    split
    · exact Prod.Lex.right _ (Nat.lt_succ_self _)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)
  refine ⟨fun n => point (loc n).1 (loc n).2,?_,?_⟩
  · intro i j eq
    obtain ⟨h,k⟩ := unique _ _ _ _ (bound i) (bound j) eq
    exact increasing.injective (congrArg toLex (Prod.ext h k))
  · intro n
    change G.Adj (point (loc n).1 (loc n).2) (point (loc (n+1)).1 (loc (n+1)).2)
    rw [next]
    generalize h : loc n = p
    obtain ⟨a,b⟩ := p
    have hb : b ≤ last a := by simpa [h] using bound n
    dsimp [step]
    split
    · exact inside a b ‹_›
    · have : b = last a := by omega
      simpa only [this] using cross a

end OrdinalRay

namespace OrdinalRay

open SimpleGraph

/-- Lifting a ray of distinct rows only requires a within-row connection
between its incoming and outgoing endpoints. The connecting finite paths
may have unbounded lengths. -/
theorem hasRay_of_linked_rows {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (row : ℕ → I) (inj : Function.Injective row) (enter leave : ℕ → V)
    (connected : ∀ n, (G.comap (fun x : V => toLex (row n,x))).Reachable (enter n) (leave n))
    (cross : ∀ n, G.Adj (toLex (row n,leave n)) (toLex (row (n+1),enter (n+1)))) :
    HasRay G := by
  classical
  let P (n : ℕ) := (connected n).some.toPath
  let w (n : ℕ) : (G.comap (fun x : V => toLex (row n,x))).Walk (enter n) (leave n) := (P n).val
  apply hasRay_of_path_segments G (fun n => (w n).length)
    (fun n k => toLex (row n,(w n).getVert k))
  · intro i j a b ha hb eq
    have ij : i = j := inj (congrArg (fun v : I ×ₗ V => (ofLex v).1) eq)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb
      (congrArg (fun v : I ×ₗ V => (ofLex v).2) eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using cross n

end OrdinalRay

namespace OrdinalRay

universe u

/-- One cell of a finite colouring of an infinite subset of the natural numbers is infinite. -/
theorem infinite_colour_cell {C : Type u} [Finite C] (S : Set ℕ) (large : S.Infinite)
    (colour : ℕ → C) : ∃ c : C, {n : ℕ | n ∈ S ∧ colour n = c}.Infinite := by
  classical
  by_contra h
  have small (c : C) : {n : ℕ | n ∈ S ∧ colour n = c}.Finite := by
    by_contra hc
    exact h ⟨c, hc⟩
  apply large
  apply (Set.finite_iUnion small).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨colour n, hn, rfl⟩

/-- Infinite Ramsey for pairs with an arbitrary finite palette. The entries of each pair
are read in subsequence order, so no symmetry assumption on the array is needed. -/
theorem homogeneous_pairs {C : Type u} [Finite C] (colour : ℕ → ℕ → C) :
    ∃ (f : ℕ → ℕ) (c : C), Function.Injective f ∧
      ∀ i j, i < j → colour (f i) (f j) = c := by
  classical
  let Reservoir := {S : Set ℕ // S.Infinite}
  let point (S : Reservoir) := S.property.nonempty.choose
  have mem (S : Reservoir) : point S ∈ S.val := S.property.nonempty.choose_spec
  let tail (S : Reservoir) := S.val \ {point S}
  have large (S : Reservoir) : (tail S).Infinite :=
    S.property.sdiff (Set.finite_singleton _)
  let key (S : Reservoir) := (infinite_colour_cell (tail S) (large S) (colour (point S))).choose
  let next (S : Reservoir) : Reservoir :=
    ⟨{n | n ∈ tail S ∧ colour (point S) n = key S},
      (infinite_colour_cell (tail S) (large S) (colour (point S))).choose_spec⟩
  let seq : ℕ → Reservoir := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ S => next S)
  have nested : Antitone (fun i => (seq i).val) := by
    apply antitone_nat_of_succ_le
    intro i n hn
    change n ∈ (next (seq i)).val at hn
    exact hn.1.1
  have later (i j : ℕ) (ij : i < j) : point (seq j) ∈ (next (seq i)).val :=
    nested (Nat.succ_le_of_lt ij) (mem (seq j))
  have apart (i j : ℕ) (ij : i < j) : point (seq i) ≠ point (seq j) := by
    intro eq
    exact (later i j ij).1.2 (Set.mem_singleton_iff.mpr eq.symm)
  obtain ⟨c, hc⟩ := infinite_colour_cell Set.univ Set.infinite_univ (fun i => key (seq i))
  let inds := Nat.nth (fun i => i ∈ (Set.univ : Set ℕ) ∧ key (seq i) = c)
  have inc : StrictMono inds := Nat.nth_strictMono hc
  have same (i : ℕ) : key (seq (inds i)) = c := (Nat.nth_mem_of_infinite hc i).2
  refine ⟨fun i => point (seq (inds i)), c, ?_, ?_⟩
  · intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (apart _ _ (inc h) eq).elim
    · exact h
    · exact (apart _ _ (inc h) eq.symm).elim
  · intro i j h
    exact (later _ _ (inc h)).2.trans (same i)

end OrdinalRay

namespace OrdinalRay

open Set Ordinal SimpleGraph

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OrdinalRay

namespace OrdinalRay

open SimpleGraph Set

/-- An endpoint of an edge to a different row. -/
def RowEndpoint {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (x : V) : Prop :=
  ∃ j : I, j ≠ i ∧ ∃ y : V, G.Adj (toLex (i,x)) (toLex (j,y))

/-- The external endpoints of the row are covered by at most k+1 connected
components. Labels on other vertices have no bearing on the condition. -/
def PortClasses {I V : Type} (G : SimpleGraph (I ×ₗ V)) (i : I) (k : ℕ) : Prop :=
  ∃ color : V → Fin (k+1), ∀ x y, RowEndpoint G i x → RowEndpoint G i y →
    color x = color y → (G.comap (fun z : V => toLex (i,z))).Reachable x y

/-- A clique of interacting rows with a uniform finite bound on the number
of components needed for the external endpoints forces an actual ray.
Color the two ends of each crossing and pass to a homogeneous subsequence.
Alternate low and high indices so both endpoints used within an intermediate
row have the same color, even if the two colors on a crossing are different. -/
theorem hasRay_of_finitely_many_port_classes {I V : Type} (G : SimpleGraph (I ×ₗ V))
    (r : ℕ → I) (inj : Function.Injective r)
    (clique : ∀ i j, i < j → (rowInteraction G).Adj (r i) (r j))
    (k : ℕ) (classes : ∀ n, PortClasses G (r n) k) : HasRay G := by
  classical
  choose color connect using classes
  have edge (i j : ℕ) (ne : i ≠ j) :
      ∃ x y : V, G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact (clique i j h).2
    · exact ((clique j i h).symm).2
  let defaultPoint := (edge 0 1 (by decide)).choose
  have choosePair (i j : ℕ) : ∃ x y : V, i ≠ j → G.Adj (toLex (r i,x)) (toLex (r j,y)) := by
    by_cases ne : i ≠ j
    · obtain ⟨x,y,h⟩ := edge i j ne
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨defaultPoint,defaultPoint,fun h => (ne h).elim⟩
  choose first last crossed using choosePair
  obtain ⟨f,c,distinct,mono⟩ := homogeneous_pairs
    (fun i j => (color i (first i j),color j (last i j)))
  let row (a : ℕ) := r (f a)
  let port (a b : ℕ) := if a < b then first (f a) (f b) else last (f b) (f a)
  have increasing_edge (a b : ℕ) (h : a < b) :
      G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    simpa [row,port,h,not_lt.mpr h.le] using crossed (f a) (f b) (distinct.ne h.ne)
  have linked (a b : ℕ) (ne : a ≠ b) : G.Adj (toLex (row a,port a b)) (toLex (row b,port b a)) := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact increasing_edge a b h
    · exact (increasing_edge b a h).symm
  have external (a b : ℕ) (ne : a ≠ b) : RowEndpoint G (row a) (port a b) :=
    ⟨row b,(inj.comp distinct).ne ne.symm,port b a,linked a b ne⟩
  have tag (a b : ℕ) (ne : a ≠ b) : color (f a) (port a b) = if a < b then c.1 else c.2 := by
    rcases lt_or_gt_of_ne ne with h | h
    · simpa [port,h] using congrArg Prod.fst (mono a b h)
    · simpa [port,not_lt.mpr h.le] using congrArg Prod.snd (mono b a h)
  let z (n : ℕ) := if n % 2 = 0 then n else n+2
  have zi : Function.Injective z := by
    intro a b h
    dsimp only [z] at h
    split_ifs at h <;> omega
  have sameSide (n : ℕ) : z (n+1) < z n ↔ z (n+1) < z (n+2) := by
    dsimp only [z]
    split_ifs <;> omega
  let enter (n : ℕ) : V := Nat.casesOn n (port (z 0) (z 1)) (fun t => port (z (t+1)) (z t))
  let leave (n : ℕ) := port (z n) (z (n+1))
  apply hasRay_of_linked_rows G (fun n => row (z n)) ((inj.comp distinct).comp zi) enter leave
  · intro n
    cases n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n =>
      have back : z (n+1) ≠ z n := zi.ne (by omega)
      have front : z (n+1) ≠ z (n+2) := zi.ne (by omega)
      apply connect (f (z (n+1))) _ _ (external _ _ back) (external _ _ front)
      rw [tag _ _ back,tag _ _ front]
      by_cases lt : z (n+1) < z n
      · simp [lt,(sameSide n).mp lt]
      · have other : ¬ z (n+1) < z (n+2) := fun h => lt ((sameSide n).mpr h)
        simp [lt,other]
  · intro n
    exact linked _ _ (zi.ne (by omega))

end OrdinalRay

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- The interaction graph for a family of rows with individually prescribed vertex types. -/
def dependentRowInteraction {I : Type} {V : I → Type} (G : SimpleGraph (Sigma V)) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : V i, ∃ y : V j, G.Adj ⟨i,x⟩ ⟨j,y⟩
  symm := ⟨fun _ _ ⟨ne,x,y,h⟩ => ⟨ne.symm,y,x,h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩


end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- For finite nonempty rows, one vertex at level k suffices in every row of
size at least k+1. At level k all edges meet a row of size exactly k+1. -/
def finiteWidthGraph {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    SimpleGraph (Σ i, Fin (a i + 1)) where
  Adj z w := z.2.val = w.2.val ∧ (a z.1 = z.2.val ∨ a w.1 = w.2.val) ∧ H.Adj z.1 w.1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem finite_width_graph_realizes {I : Type} (a : I → ℕ) (H : SimpleGraph I) :
    dependentRowInteraction (finiteWidthGraph a H) = H := by
  ext i j
  constructor
  · rintro ⟨_,x,y,h⟩
    exact h.2.2
  · intro h
    let k := min (a i) (a j)
    let x : Fin (a i + 1) := ⟨k,Nat.lt_succ_of_le (min_le_left _ _)⟩
    let y : Fin (a j + 1) := ⟨k,Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨h.ne,x,y,rfl,?_,h⟩
    rcases le_total (a i) (a j) with le | le
    · exact Or.inl (min_eq_left le).symm
    · exact Or.inr (min_eq_right le).symm

theorem finite_width_graph_rayless {I : Type} (a : I → ℕ) (few : ∀ k, {i | a i = k}.Finite)
    (H : SimpleGraph I) : ¬ HasRay (finiteWidthGraph a H) := by
  classical
  rintro ⟨p, inj, step⟩
  let k := (p 0).2.val
  have level (n : ℕ) : (p n).2.val = k := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).1.symm.trans ih
  have pick (n : ℕ) : ∃ d : Fin 2, a (p (2*n+d.val)).1 = k := by
    rcases (step (2*n)).2.1 with h | h
    · exact ⟨0,by simpa using h.trans (level (2*n))⟩
    · exact ⟨1,h.trans (level (2*n+1))⟩
  choose d good using pick
  let t (n : ℕ) := 2*n+(d n).val
  let c (n : ℕ) : {i | a i = k} := ⟨(p (t n)).1,good n⟩
  let center (i : I) : Σ j, Fin (a j + 1) := ⟨i,Fin.last (a i)⟩
  have center_eq (z : Σ j, Fin (a j + 1)) (h : z.2.val = a z.1) : z = center z.1 := by
    rcases z with ⟨i,v⟩
    exact congrArg (Sigma.mk i) (Fin.ext h)
  have id (n : ℕ) : p (t n) = center (c n).val :=
    center_eq _ ((level (t n)).trans (good n).symm)
  have distinct : Function.Injective c := by
    intro n m h
    have eq := inj ((id n).trans ((congrArg (fun z : {i | a i = k} => center z.val) h).trans (id m).symm))
    have nlt := (d n).isLt
    have mlt := (d m).isLt
    dsimp only [t] at eq
    omega
  have large : ℵ₀ ≤ #({i | a i = k} : Set I) := by
    simpa using Cardinal.mk_le_of_injective distinct
  exact (Cardinal.lt_aleph0_iff_set_finite.mpr (few k)).not_ge large

/-- A clique of uniformly finite rows in a rayless graph has finitely many rows. -/
theorem finite_width_clique_class {I : Type} (a : I → ℕ) (G : SimpleGraph (Σ i, Fin (a i + 1)))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) (k : ℕ) :
    {i | a i = k}.Finite := by
  classical
  by_contra bad
  let B := {i : I | a i = k}
  have : Infinite B := Set.infinite_coe_iff.mpr bad
  let r := Infinite.natEmbedding B
  let e (n : ℕ) : Fin (k+1) ≃ Fin (a (r n).val + 1) := finCongr (by rw [(r n).property])
  let f (z : ℕ ×ₗ Fin (k+1)) : Σ i, Fin (a i + 1) :=
    ⟨(r (ofLex z).1).val,e (ofLex z).1 (ofLex z).2⟩
  have inj : Function.Injective f := by
    rintro ⟨n,x⟩ ⟨m,y⟩ eq
    have nm : n = m := r.injective (Subtype.ext (congrArg Sigma.fst eq))
    subst m
    have xy : x = y := (e n).injective (eq_of_heq (Sigma.mk.inj eq).2)
    cases xy
    rfl
  let K := G.comap f
  have clique (n m : ℕ) (lt : n < m) : (rowInteraction K).Adj n m := by
    have ne : (r n).val ≠ (r m).val := fun h => lt.ne (r.injective (Subtype.ext h))
    have hit : (dependentRowInteraction G).Adj (r n).val (r m).val := by rw [complete]; exact ne
    obtain ⟨x,y,edge⟩ := hit.2
    refine ⟨lt.ne,(e n).symm x,(e m).symm y,?_⟩
    change G.Adj ⟨(r n).val,(e n) ((e n).symm x)⟩ ⟨(r m).val,(e m) ((e m).symm y)⟩
    simpa only [Equiv.apply_symm_apply] using edge
  have classes (n : ℕ) : PortClasses K n k := by
    refine ⟨id,?_⟩
    intro x y _ _ h
    exact (show x = y from h) ▸ SimpleGraph.Reachable.refl _
  obtain ⟨p, distinct, edges⟩ := hasRay_of_finitely_many_port_classes K id Function.injective_id clique k classes
  exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩

/-- All graphs are realizable with these finite, nonempty prescribed rows
exactly when every individual finite row size occurs only finitely often. -/
theorem all_finite_row_graphs_iff {I : Type} (a : I → ℕ) :
    (∀ H : SimpleGraph I, ∃ G : SimpleGraph (Σ i, Fin (a i + 1)),
      ¬ HasRay G ∧ dependentRowInteraction G = H) ↔ ∀ k, {i | a i = k}.Finite := by
  constructor
  · intro all
    obtain ⟨G,rayless,complete⟩ := all ⊤
    exact finite_width_clique_class a G rayless complete
  · intro few H
    exact ⟨finiteWidthGraph a H,finite_width_graph_rayless a few H,finite_width_graph_realizes a H⟩

end OrdinalRay

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Restriction to chosen rows, with any rowwise change of coordinates,
preserves a complete crossing graph and the absence of rays. -/
theorem complete_row_restriction {I J : Type} {V : I → Type} {W : J → Type}
    (e : J ↪ I) (d : ∀ j, W j ≃ V (e j)) (G : SimpleGraph (Sigma V))
    (rayless : ¬ HasRay G) (complete : dependentRowInteraction G = ⊤) :
    ∃ K : SimpleGraph (Sigma W), ¬ HasRay K ∧ dependentRowInteraction K = ⊤ := by
  let f (z : Sigma W) : Sigma V := ⟨e z.1,d z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) ((d i).injective (eq_of_heq (Sigma.mk.inj eq).2))
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    constructor
    · exact fun h => h.1
    · intro ne
      have hit : (dependentRowInteraction G).Adj (e i) (e j) := by
        rw [complete]; exact fun eq => ne (e.injective eq)
      obtain ⟨x,y,edge⟩ := hit.2
      refine ⟨ne,(d i).symm x,(d j).symm y,?_⟩
      change G.Adj ⟨e i,d i ((d i).symm x)⟩ ⟨e j,d j ((d j).symm y)⟩
      simpa only [Equiv.apply_symm_apply] using edge


end OrdinalRay

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Choosing a subfamily takes the induced crossing graph on its indices. -/
theorem restrict_row_interactions {I J : Type} {V : I → Type} (e : J ↪ I)
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ K : SimpleGraph (Σ j, V (e j)), ¬ HasRay K ∧
      dependentRowInteraction K = (dependentRowInteraction G).comap e := by
  let f (z : Σ j, V (e j)) : Sigma V := ⟨e z.1,z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have ij : i = j := e.injective (congrArg Sigma.fst eq)
    subst j
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj eq).2)
  refine ⟨G.comap f,?_,?_⟩
  · rintro ⟨p,distinct,edge⟩
    exact rayless ⟨f ∘ p,inj.comp distinct,edge⟩
  · ext i j
    exact ⟨fun h => ⟨fun eq => h.1 (e.injective eq),h.2⟩,
      fun h => ⟨fun eq => h.1 (congrArg e eq),h.2⟩⟩

/-- An infinite class of rows of a fixed positive finite width contains
infinitely many pairwise noninteracting whole rows in every rayless graph. -/
theorem infinite_independent_rows_of_finite_width {I : Type} {V : I → Type} (k : ℕ)
    (B : Set I) (many : B.Infinite) (size : ∀ i ∈ B, #(V i) = ((k+1 : ℕ) : Cardinal))
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ S : Set I, S ⊆ B ∧ S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S := by
  classical
  let _ : Infinite B := Set.infinite_coe_iff.mpr many
  let r : ℕ ↪ I := (Infinite.natEmbedding B).trans ⟨Subtype.val,Subtype.val_injective⟩
  have rb (n : ℕ) : r n ∈ B := (Infinite.natEmbedding B n).property
  let H := dependentRowInteraction G
  let col (n m : ℕ) : Bool := decide (H.Adj (r n) (r m))
  obtain ⟨v,c,vinj,same⟩ := homogeneous_pairs col
  let e : ℕ ↪ I := ⟨r ∘ v,r.injective.comp vinj⟩
  have below {n m : ℕ} (lt : n < m) : H.Adj (e n) (e m) ↔ c = true := by
    have h : decide (H.Adj (e n) (e m)) = c := same n m lt
    rw [← h,decide_eq_true_eq]
  have hom {n m : ℕ} (ne : n ≠ m) : H.Adj (e n) (e m) ↔ c = true := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact below lt
    · exact (H.adj_comm _ _).trans (below gt)
  cases hc : c with
  | false =>
    refine ⟨Set.range e,?_,Set.infinite_range_of_injective e.injective,?_⟩
    · rintro _ ⟨n,rfl⟩; exact rb (v n)
    · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne edge
      have eq := (hom (fun h => ne (congrArg e h))).mp edge
      simp [hc] at eq
  | true =>
    obtain ⟨K,ray,cross⟩ := restrict_row_interactions e G rayless
    have top : dependentRowInteraction K = ⊤ := by
      ext n m
      constructor
      · exact fun h => h.1
      · intro ne
        rw [cross]
        exact (hom ne).mpr hc
    let d (n : ℕ) : Fin (k+1) ≃ V (e n) :=
      (Cardinal.eq.mp (by simpa using (size (e n) (rb (v n))).symm)).some
    obtain ⟨K',ray',top'⟩ := complete_row_restriction (Function.Embedding.refl ℕ) d K ray top
    have finite := finite_width_clique_class (fun _ : ℕ => k) K' ray' top' k
    have small : (Set.univ : Set ℕ).Finite := by simpa using finite
    exact (Set.infinite_univ small).elim

/-- A finite nonempty width profile forces an infinite independent family
of whole rows exactly when some finite width is repeated infinitely often. -/
theorem finite_rows_force_infinite_independence_iff {I : Type} (a : I → ℕ) :
    (∀ G : SimpleGraph (Σ i, Fin (a i + 1)), ¬ HasRay G →
      ∃ S : Set I, S.Infinite ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    ∃ k : ℕ, {i | a i = k}.Infinite := by
  classical
  constructor
  · intro force
    by_contra! few
    obtain ⟨G,ray,cross⟩ := (all_finite_row_graphs_iff a).mpr few ⊤
    obtain ⟨S,inf,ind⟩ := force G ray
    have sub : S.Subsingleton := by
      intro i hi j hj
      by_contra ne
      exact ind hi hj ne (by rw [cross]; exact ne)
    exact inf sub.finite
  · rintro ⟨k,many⟩ G rayless
    obtain ⟨S,_,inf,ind⟩ := infinite_independent_rows_of_finite_width k {i | a i = k} many
      (fun i hi => by change a i = k at hi; simp [hi]) G rayless
    exact ⟨S,inf,ind⟩

end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Finite unions of the local edge lists give a finite orientation of the
crossing graph when each individual row is finite. -/
theorem finite_row_edge_lists {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) :
    ∃ T : I → Finset I, ∀ i j, (dependentRowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let T (i : I) := Finset.univ.biUnion (fun v : V i => (F ⟨i,v⟩).image Sigma.fst)
  have hit {i j : I} {x : V i} {y : V j} (edge : (⟨j,y⟩ : Sigma V) ∈ F ⟨i,x⟩) : j ∈ T i :=
    Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨⟨j,y⟩,edge,rfl⟩⟩
  refine ⟨T,?_⟩
  rintro i j ⟨_,x,y,edge⟩
  exact (cover _ _ edge).imp hit hit

/-- A finite-valued set mapping on any uncountable well-order has a free
subset of full cardinality, including at singular cardinals of cofinality ω. -/
theorem full_free_set_finite_map {O : Type} [LinearOrder O] [WellFoundedLT O]
    (unc : ℵ₀ < #O) (F : O → Finset O) :
    ∃ A : Set O, #A = #O ∧ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → y ∉ F x := by
  by_cases big : Order.succ ℵ₀ < #O
  · obtain ⟨A,size,free⟩ := hajnal_free_set_bounded ℵ₀ (#O) le_rfl big le_rfl
      (fun x => (F x : Set O)) (fun x => (Cardinal.lt_aleph0_iff_set_finite.mpr (F x).finite_toSet).le)
    exact ⟨A,le_antisymm (Cardinal.mk_set_le A) size,free⟩
  · have eq : #O = Order.succ ℵ₀ := le_antisymm (le_of_not_gt big) (Order.succ_le_of_lt unc)
    have minimum (P : O → Prop) (h : ∃ x, P x) :
        ∃ x, P x ∧ ∀ y, P y → ¬ y < x := wellFounded_lt.has_min {x | P x} h
    obtain ⟨c,proper⟩ := color_finitely_enumerated_map (fun x y : O => x < y)
      wellFounded_lt lt_trichotomy minimum (fun x => (F x).toList)
    have small : #(ℕ × List ℕ) < (#O).ord.cof := by
      rw [eq,(Cardinal.isRegular_succ (c := ℵ₀) le_rfl).cof_ord]
      exact Cardinal.mk_le_aleph0.trans_lt (Order.lt_succ ℵ₀)
    obtain ⟨_,A,_,size,same⟩ := Cardinal.infinite_pigeonhole_set
      (fun x : (Set.univ : Set O) => c x.val) (#O) (by simp) unc.le small
    refine ⟨A,le_antisymm (Cardinal.mk_set_le A) size,?_⟩
    intro x hx y hy ne hit
    exact proper x y ne (Finset.mem_toList.mpr hit) ((same hx).trans (same hy).symm)

/-- Every uncountable prescribed family of finite rows has an independent
subfamily of the full cardinality of the prescribed family. -/
theorem full_independent_finite_rows {I : Type} {V : I → Type} [∀ i, Fintype (V i)]
    (G : SimpleGraph (Sigma V)) (rayless : ¬ HasRay G) (J : Set I) (unc : ℵ₀ < #J) :
    ∃ A : Set I, A ⊆ J ∧ #A = #J ∧ (dependentRowInteraction G).IsIndepSet A := by
  classical
  obtain ⟨T,cover⟩ := finite_row_edge_lists G rayless
  let O := (#J).ord.ToType
  have sz : #O = #J := by simp [O]
  let e : O ≃ J := (Cardinal.eq.mp sz).some
  let q : O ↪ I := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let F (x : O) : Finset O := ((T (q x)).preimage q q.injective.injOn)
  obtain ⟨S,full,free⟩ := full_free_set_finite_map (unc.trans_eq sz.symm) F
  refine ⟨q '' S,?_,(Cardinal.mk_image_eq q.injective).trans (full.trans sz),?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact (e x).property
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ne edge
    have xy : x ≠ y := fun h => ne (congrArg q h)
    rcases cover _ _ edge with hit | hit
    · exact free x hx y hy xy (Finset.mem_preimage.mpr hit)
    · exact free y hy x hx xy.symm (Finset.mem_preimage.mpr hit)

/-- For positive finite row sizes, forcing a full-cardinality independent
family is equivalent to having at most one row or infinitely many of one size. -/
theorem finite_rows_force_full_independence_iff {I : Type} (a : I → ℕ) :
    (∀ G : SimpleGraph (Σ i, Fin (a i + 1)), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (dependentRowInteraction G).IsIndepSet S) ↔
    #I ≤ 1 ∨ ∃ k : ℕ, {i | a i = k}.Infinite := by
  classical
  constructor
  · intro force
    by_cases few : ∃ k : ℕ, {i | a i = k}.Infinite
    · exact Or.inr few
    left
    have finite (k : ℕ) : {i | a i = k}.Finite := by
      by_contra infinite
      exact few ⟨k,infinite⟩
    obtain ⟨G,ray,cross⟩ := (all_finite_row_graphs_iff a).mpr finite ⊤
    obtain ⟨S,full,ind⟩ := force G ray
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    exact ind hi hj ne (by rw [cross]; exact ne)
  · rintro (tiny | many) G ray
    · have sub : (Set.univ : Set I).Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp
        (by simpa using tiny)
      exact ⟨Set.univ,by simp,fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · by_cases unc : ℵ₀ < #I
      · obtain ⟨S,_,full,ind⟩ := full_independent_finite_rows G ray Set.univ (by simpa using unc)
        exact ⟨S,by simpa using full,ind⟩
      · obtain ⟨S,inf,ind⟩ := (finite_rows_force_infinite_independence_iff a).mpr many G ray
        have large : ℵ₀ ≤ #S := le_of_not_gt (fun small => inf (Cardinal.lt_aleph0_iff_set_finite.mp small))
        exact ⟨S,le_antisymm (Cardinal.mk_set_le S) ((le_of_not_gt unc).trans large),ind⟩

end OrdinalRay

namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Join two different parts exactly when an edge of the original graph
has one endpoint in each. The parts need not exhaust the vertex set. -/
def pieceInteraction {I V : Type} (G : SimpleGraph V) (B : I → Set V) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x : B i, ∃ y : B j, G.Adj x.val y.val
  symm := ⟨fun _ _ ⟨ne,x,y,edge⟩ => ⟨ne.symm,y,x,edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Contracting pairwise disjoint connected vertex sets preserves raylessness,
even when the individual sets have arbitrary infinite cardinalities. -/
theorem rayless_piece_interaction {I V : Type} (G : SimpleGraph V) (ray : ¬ HasRay G)
    (B : I → Set V) (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (conn : ∀ i (x y : B i), (G.induce (B i)).Reachable x y) :
    ¬ HasRay (pieceInteraction G B) := by
  classical
  rintro ⟨p,inj,edges⟩
  have cross (n : ℕ) : ∃ x : B (p n), ∃ y : B (p (n+1)), G.Adj x.val y.val := (edges n).2
  choose leave arrive edge using cross
  let enter : (n : ℕ) → B (p n)
    | 0 => leave 0
    | n+1 => arrive n
  let P (n : ℕ) := (conn (p n) (enter n) (leave n)).some.toPath
  let w (n : ℕ) : (G.induce (B (p n))).Walk (enter n) (leave n) := (P n).val
  apply ray
  apply hasRay_of_path_segments G (fun n => (w n).length) (fun n k => ((w n).getVert k).val)
  · intro i j a b ha hb eq
    have ij : i = j := by
      by_contra ne
      have d := Set.disjoint_left.mp (disj (p i) (p j) (fun h => ne (inj h)))
      exact d ((w i).getVert a).property (eq ▸ ((w j).getVert b).property)
    subst j
    exact ⟨rfl,(P i).property.getVert_injOn ha hb (Subtype.ext eq)⟩
  · intro n k hk
    exact (w n).adj_getVert_succ hk
  · intro n
    simpa only [Walk.getVert_length,Walk.getVert_zero] using edge n

/-- Every infinite family of disjoint connected vertex sets in a rayless
graph has an equally large subfamily with no edges between different sets.
Neither the sizes of the sets nor the cofinality of the index cardinal is restricted. -/
theorem full_separated_connected_pieces {I V : Type} [Infinite I] (G : SimpleGraph V)
    (ray : ¬ HasRay G) (B : I → Set V) (disj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (conn : ∀ i (x y : B i), (G.induce (B i)).Reachable x y) :
    ∃ S : Set I, #S = #I ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ x ∈ B i, ∀ y ∈ B j, ¬ G.Adj x y := by
  let Q := pieceInteraction G B
  let idx (z : Σ _ : I, Fin 1) := z.1
  have inj : Function.Injective idx := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    change i = j at eq
    subst j
    exact congrArg (Sigma.mk i) (Subsingleton.elim x y)
  let K := Q.comap idx
  have rayK : ¬ HasRay K := by
    rintro ⟨f,distinct,step⟩
    exact rayless_piece_interaction G ray B disj conn ⟨idx ∘ f,inj.comp distinct,step⟩
  have many : ∃ k : ℕ, {i : I | (fun _ : I => (0 : ℕ)) i = k}.Infinite :=
    ⟨0,by simpa using (Set.infinite_univ : (Set.univ : Set I).Infinite)⟩
  obtain ⟨S,size,ind⟩ := (finite_rows_force_full_independence_iff (fun _ : I => 0)).mpr (Or.inr many) K rayK
  refine ⟨S,size,?_⟩
  intro i hi j hj ne x hx y hy edge
  exact ind hi hj ne ⟨ne,0,0,ne,⟨x,hx⟩,⟨y,hy⟩,edge⟩

end OrdinalRay


namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- At every uncountable cardinal, a family of nonempty finite vertex sets
has a transversal smaller than that cardinal or has that many pairwise
disjoint members with no edges between them in a rayless graph. Finite
set sizes may vary without any common finite bound. -/
theorem uncountable_finite_pattern_packing_iff {I : Type} (G : SimpleGraph I)
    (ray : ¬ HasRay G) (κ : Cardinal.{0}) (unc : ℵ₀ < κ) (P : Finset I → Prop) :
    (∀ C : Set I, #C < κ → ∃ F : Finset I, P F ∧ F.Nonempty ∧ ∀ x ∈ F, x ∉ C) ↔
      ∃ F : κ.ord.ToType → Finset I, (∀ i, P (F i) ∧ (F i).Nonempty) ∧
        ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  let O := κ.ord.ToType
  have cardO : #O = κ := by simp [O]
  constructor
  · intro free
    let Good (i : O) (old : ∀ j : O, j < i → Finset I) (F : Finset I) :=
      P F ∧ F.Nonempty ∧ ∀ j (h : j < i), ∀ x ∈ F, x ∉ old j h
    have next (i : O) (old : ∀ j : O, j < i → Finset I) : ∃ F, Good i old F := by
      let parts (j : Set.Iio i) : Set I := old j.val j.property
      have count (j : Set.Iio i) : #(parts j) ≤ ℵ₀ := Cardinal.mk_le_aleph0
      have small : #(⋃ j, parts j) < κ := (Cardinal.mk_iUnion_le parts).trans_lt
        (Cardinal.mul_lt_of_lt unc.le ((Cardinal.mk_Iio_lt i (by change (#O).ord = Ordinal.type (fun x y : O => x < y); simp [O])).trans_eq cardO) ((ciSup_le' count).trans_lt unc))
      obtain ⟨F,g,ne,miss⟩ := free _ small
      exact ⟨F,g,ne,fun j h x hx mem => miss x hx (Set.mem_iUnion.mpr ⟨⟨j,h⟩,mem⟩)⟩
    let pick (i : O) (old : ∀ j : O, j < i → Finset I) := (next i old).choose
    let E : O → Finset I := wellFounded_lt.fix pick
    have eqn (i : O) : E i = pick i (fun j _ => E j) := WellFounded.fix_eq _ _ _
    have spec (i : O) : Good i (fun j _ => E j) (E i) :=
      (congrArg (Good i (fun j _ => E j)) (eqn i)).mpr (next i (fun j _ => E j)).choose_spec
    have disjoint {i j : O} (ij : i ≠ j) {x y : I} (hx : x ∈ E i) (hy : y ∈ E j) : x ≠ y := by
      rintro rfl
      rcases lt_or_gt_of_ne ij with earlier | later
      · exact (spec j).2.2 i earlier x hy hx
      · exact (spec i).2.2 j later x hx hy
    let v (z : Σ i : O, (E i : Set I)) : I := z.2.val
    have inj : Function.Injective v := by
      rintro ⟨i,x⟩ ⟨j,y⟩ eq
      have ij : i = j := by by_contra ne; exact disjoint ne x.property y.property eq
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext eq)
    let K := G.comap v
    have rayK : ¬ HasRay K := by
      rintro ⟨f,distinct,edge⟩
      exact ray ⟨v ∘ f,inj.comp distinct,edge⟩
    obtain ⟨A,_,size,ind⟩ := full_independent_finite_rows K rayK Set.univ
      (by simpa [cardO] using unc)
    have cardA : #A = #O := by simpa using size
    let e : O ≃ A := (Cardinal.eq.mp cardA.symm).some
    refine ⟨fun i => E (e i).val,fun i => ⟨(spec _).1,(spec _).2.1⟩,?_⟩
    intro i j ij x hx y hy
    have ne : (e i).val ≠ (e j).val := fun h => ij (e.injective (Subtype.ext h))
    exact ⟨disjoint ne hx hy,fun edge =>
      ind (e i).property (e j).property ne ⟨ne,⟨x,hx⟩,⟨y,hy⟩,edge⟩⟩
  · rintro ⟨F,good,apart⟩ C small
    by_contra no
    have hits (i : O) : ∃ x ∈ F i, x ∈ C := by
      by_contra none
      exact no ⟨F i,(good i).1,(good i).2,fun x hx hc => none ⟨x,hx,hc⟩⟩
    choose x hx hc using hits
    let t : O → C := fun i => ⟨x i,hc i⟩
    have inj : Function.Injective t := by
      intro i j eq
      by_contra ne
      exact (apart i j ne _ (hx i) _ (hx j)).1 (congrArg (fun z : C => z.val) eq)
    exact small.not_ge (cardO ▸ Cardinal.mk_le_of_injective inj)

end OrdinalRay


namespace OrdinalRay

open Set Cardinal SimpleGraph
open scoped Cardinal

/-- Connectedness removes the countable-cardinal exception in the packing
theorem for nonempty finite sets of arbitrarily varying sizes. -/
theorem connected_finite_pattern_packing_iff {V : Type} (G : SimpleGraph V) (ray : ¬ HasRay G)
    (κ : Cardinal.{0}) (inf : ℵ₀ ≤ κ) (P : Finset V → Prop)
    (conn : ∀ F, P F → ∀ x y : (F : Set V), (G.induce (F : Set V)).Reachable x y) :
    (∀ C : Set V, #C < κ → ∃ F : Finset V, P F ∧ F.Nonempty ∧ ∀ x ∈ F, x ∉ C) ↔
      ∃ F : κ.ord.ToType → Finset V, (∀ i, P (F i) ∧ (F i).Nonempty) ∧
        ∀ i j, i ≠ j → ∀ x ∈ F i, ∀ y ∈ F j, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  rcases eq_or_lt_of_le inf with eq | unc
  · subst κ
    let O := (ℵ₀ : Cardinal.{0}).ord.ToType
    have cardO : #O = ℵ₀ := by simp [O]
    constructor
    · intro free
      have fresh (C : Finset V) := free (C : Set V)
        (Cardinal.lt_aleph0_iff_set_finite.mpr C.finite_toSet)
      choose pick good nonempty outside using fresh
      let pool : ℕ → Finset V := Nat.rec ∅ (fun _ C => C ∪ pick C)
      let E (i : ℕ) := pick (pool i)
      have mono : Monotone pool := monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)
      have sep {i j : ℕ} (lt : i < j) {x : V} (hx : x ∈ E i) : x ∉ E j := by
        have member : x ∈ pool (i+1) := Finset.mem_union_right _ hx
        exact fun hy => outside (pool j) x hy (mono (Nat.succ_le_of_lt lt) member)
      have disj (i j : ℕ) (ne : i ≠ j) : Disjoint (E i : Set V) (E j : Set V) := by
        apply Set.disjoint_left.mpr
        intro x hx hy
        rcases lt_or_gt_of_ne ne with lt | gt
        · exact sep lt hx hy
        · exact sep gt hy hx
      obtain ⟨S,size,anti⟩ := full_separated_connected_pieces G ray (fun i => (E i : Set V))
        disj (fun i => conn (E i) (good _))
      let e : O ≃ S := (Cardinal.eq.mp (cardO.trans (by simpa using size.symm))).some
      refine ⟨fun i => E (e i).val,fun i => ⟨good _,nonempty _⟩,?_⟩
      intro i j ij x hx y hy
      have ne : (e i).val ≠ (e j).val := fun h => ij (e.injective (Subtype.ext h))
      exact ⟨fun h => Set.disjoint_left.mp (disj _ _ ne) hx (h ▸ hy),
        anti _ (e i).property _ (e j).property ne _ hx _ hy⟩
    · rintro ⟨F,good,apart⟩ C small
      by_contra no
      have hit (i : O) : ∃ x ∈ F i, x ∈ C := by
        by_contra none
        exact no ⟨F i,(good i).1,(good i).2,fun x hx hc => none ⟨x,hx,hc⟩⟩
      choose x hx hc using hit
      let inc : O → C := fun i => ⟨x i,hc i⟩
      have inj : Function.Injective inc := by
        intro i j h
        by_contra ij
        exact (apart i j ij _ (hx i) _ (hx j)).1 (congrArg (fun z : C => z.val) h)
      exact small.not_ge (cardO ▸ Cardinal.mk_le_of_injective inj)
  · exact uncountable_finite_pattern_packing_iff G ray κ unc P

end OrdinalRay

#print axioms OrdinalRay.connected_finite_pattern_packing_iff

#eval Lean.versionString
