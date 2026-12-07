import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Countable
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.Tactic.GCongr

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

#print axioms OrdinalRay.wellFounded_pair_coloring
#print axioms OrdinalRay.available_of_indexed_enumeration
#print axioms OrdinalRay.available_of_enumeration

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
  letI : (p : Prop) → Decidable p := Classical.propDecidable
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
      rw [dif_pos ok]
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

#print axioms OrdinalRay.color_indexed_map_local_palette
#print axioms OrdinalRay.color_indexed_map
#print axioms OrdinalRay.indexed_boolean_sequences_escape
#print axioms OrdinalRay.boolean_coloring_of_indexed_edges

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
  letI : (p : Prop) → Decidable p := Classical.propDecidable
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
    rw [dif_pos h]
    exact congrArg some (congrArg Subtype.val (injective x _ a (Classical.choose_spec h)))
  · intro witness
    cases witness with
    | intro j eq =>
      cases Classical.em (∃ a : S x, index x a = j) with
      | inl h =>
        dsimp only [step] at eq
        rw [dif_pos h] at eq
        exact (Option.some.inj eq) ▸ (Classical.choose h).property
      | inr h =>
        dsimp only [step] at eq
        rw [dif_neg h] at eq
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

#print axioms OrdinalRay.enumerate_injected_successors
#print axioms OrdinalRay.color_locally_injected_map
#print axioms OrdinalRay.free_class_of_local_injections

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

#print axioms OrdinalRay.free_set_of_bounded_map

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

#print axioms OrdinalRay.cofinal_cardinal_layers
#print axioms OrdinalRay.union_below_cofinality
#print axioms OrdinalRay.large_after_deletion
#print axioms OrdinalRay.large_layer_of_cover
#print axioms OrdinalRay.bounded_degree_layer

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

#print axioms OrdinalRay.free_row_of_bounded_map
#print axioms OrdinalRay.bounded_row_deletion_small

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
  exact wellFounded_lt.min_le (s := {i | y ∈ forwardHull F i})
    (forwardHull_step F (mem_forwardHull_leader F x) h)

theorem countable_forwardLeader_fiber (F : V → Set V) (small : ∀ x, (F x).Countable)
    (i : V) : {x | forwardLeader F x = i}.Countable := by
  apply (countable_forwardHull F small i).mono
  intro x hx
  change forwardLeader F x = i at hx
  exact hx ▸ mem_forwardHull_leader F x

end OrdinalRay

#print axioms OrdinalRay.mem_forwardHull_self
#print axioms OrdinalRay.forwardHull_step
#print axioms OrdinalRay.countable_forwardHull
#print axioms OrdinalRay.mem_forwardHull_leader
#print axioms OrdinalRay.forwardLeader_le_of_step
#print axioms OrdinalRay.countable_forwardLeader_fiber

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
    letI : Countable (earlier x) := small'.to_subtype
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

#print axioms OrdinalRay.color_countable_set_map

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
  letI : Uncountable C := Cardinal.aleph0_lt_mk_iff.mp (by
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

#print axioms OrdinalRay.free_set_of_countable_map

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

#print axioms OrdinalRay.free_row_in_reservoir
#print axioms OrdinalRay.countable_row_deletion_small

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

#print axioms OrdinalRay.choose_rows_from_reservoirs
#print axioms OrdinalRay.choose_free_rows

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
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let label (n : J) := if h : ∃ z, hits n z then Classical.choose h else base
  cases bound label with
  | intro c upper =>
    refine ⟨c, ?_⟩
    intro n z h
    have has : ∃ t, hits n t := ⟨z, h⟩
    have picked : label n = z := by
      dsimp only [label]
      rw [dif_pos has]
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

#print axioms OrdinalRay.bound_indexed_labels
#print axioms OrdinalRay.bound_countably_many_labels
#print axioms OrdinalRay.previous_hit_label_unique
#print axioms OrdinalRay.bound_indexed_hits_in_previous_rows
#print axioms OrdinalRay.bound_hits_in_previous_rows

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

#print axioms OrdinalRay.separate_indexed_previous_rows
#print axioms OrdinalRay.separate_previous_rows
#print axioms OrdinalRay.diagonal_indexed_free_rows
#print axioms OrdinalRay.diagonal_free_rows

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

#print axioms OrdinalRay.strict_bound_of_small_domain
#print axioms OrdinalRay.full_monochromatic_columns
#print axioms OrdinalRay.cardinal_diagonal_free_rows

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
        rw [dif_pos found] at h
        exact Option.some.inj h
      exact eq ▸ Classical.choose_spec found
    | inr none =>
      unfold restrictEntry at h
      rw [dif_neg none] at h
      cases h
  · intro h
    have found : ∃ z, a = some (e z) := ⟨y,h⟩
    unfold restrictEntry
    rw [dif_pos found]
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

#print axioms OrdinalRay.restrictEntry_eq_some_iff
#print axioms OrdinalRay.free_union_of_indexed_rows
#print axioms OrdinalRay.free_union_of_disjoint_rows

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

#print axioms OrdinalRay.free_set_from_bounded_rows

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
  letI : Nonempty Z := Cardinal.mk_ne_zero_iff.mp (by rw [cardZ]; exact cutRegular.ne_zero)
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

#print axioms OrdinalRay.singular_free_set_of_bounded_map
#print axioms OrdinalRay.hajnal_free_set_bounded

end SourceHajnalBoundedFreeSet

section SourceSmallCardinalUnions

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- A union of at most κ sets of size at most κ has size at most κ. -/
theorem mk_iUnion_le_infinite_cardinal {I X : Type} {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) (bound : #I ≤ κ) (S : I → Set X)
    (pieces : ∀ i, #(S i) ≤ κ) : #(⋃ i, S i) ≤ κ := by
  have upper : (⨆ i, #(S i)) ≤ κ := ciSup_le' pieces
  exact (Cardinal.mk_iUnion_le S).trans (calc
    #I * (⨆ i, #(S i)) ≤ κ * κ := by gcongr
    _ = κ := Cardinal.mul_eq_self infinite)

end OrdinalRay

#print axioms OrdinalRay.mk_iUnion_le_infinite_cardinal

end SourceSmallCardinalUnions

section SourceSmallPairLists

namespace OrdinalRay

open Cardinal Set
open scoped Cardinal

/-- If lists of size at most κ cover every pair in one direction, the whole
set has size at most κ⁺.  No regularity assumption on κ is needed. -/
theorem small_pair_lists_cardinal_bound {I : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (S : I → Set I) (small : ∀ i, #(S i) ≤ κ)
    (covers : ∀ i j, i ≠ j → j ∈ S i ∨ i ∈ S j) : #I ≤ Order.succ κ := by
  classical
  by_contra! large
  let K := (Order.succ κ).ord.ToType
  have size : #K = Order.succ κ := by simp [K]
  have gap : κ < Order.succ κ := Order.lt_succ κ
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (size.le.trans large.le)
  let U : Set I := Set.range e ∪ ⋃ k : K, S (e k)
  have urange : #(Set.range e) = Order.succ κ := (Cardinal.mk_range_eq _ e.injective).trans size
  have usize : #U ≤ Order.succ κ := (Cardinal.mk_union_le _ _).trans (calc
    #(Set.range e) + #(⋃ k : K, S (e k)) ≤ Order.succ κ + Order.succ κ :=
      add_le_add urange.le (mk_iUnion_le_infinite_cardinal (infinite.trans gap.le)
        size.le _ (fun k => (small (e k)).trans gap.le))
    _ = _ := Cardinal.add_eq_self (infinite.trans gap.le))
  obtain ⟨x,hx⟩ : ∃ x : I, x ∉ U := by
    by_contra! full
    have eq : U = Set.univ := Set.eq_univ_of_forall full
    rw [eq, Cardinal.mk_univ] at usize
    exact large.not_ge usize
  have incl : Set.range e ⊆ S x := by
    rintro _ ⟨k,rfl⟩
    have ne : e k ≠ x := fun eq => hx (Or.inl ⟨k,eq⟩)
    exact (covers (e k) x ne).resolve_left (fun h => hx (Or.inr (Set.mem_iUnion.mpr ⟨k,h⟩)))
  exact gap.not_ge (urange.symm.le.trans ((Cardinal.mk_le_mk_of_subset incl).trans (small x)))

end OrdinalRay

#print axioms OrdinalRay.small_pair_lists_cardinal_bound

end SourceSmallPairLists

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

#print axioms OrdinalRay.reachable_crosses_cut
#print axioms OrdinalRay.bad_component_of_not_natColorable
#print axioms OrdinalRay.natColorableOn_of_delete

end SourceRaylessColorComponents

section SourceRay

namespace OrdinalRay

universe u

def HasRay {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1))

end OrdinalRay

#print axioms OrdinalRay.HasRay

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

#print axioms OrdinalRay.inducedComponentSet_properties
#print axioms OrdinalRay.hasRay_of_component_induction_failure
#print axioms OrdinalRay.rayless_component_induction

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

#print axioms OrdinalRay.finite_edge_lists_of_rayless

end SourceRaylessEdgeLists

section SourceRowInteractionGraph

namespace OrdinalRay

open SimpleGraph

/-- Two distinct rows interact when an edge of the original graph runs
between them. The vertices witnessing different interactions may differ. -/
def rowInteraction {I V : Type} (G : SimpleGraph (I ×ₗ V)) : SimpleGraph I where
  Adj i j := i ≠ j ∧ ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))
  symm := ⟨fun _ _ ⟨ne, x, y, edge⟩ => ⟨ne.symm, y, x, edge.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end OrdinalRay

end SourceRowInteractionGraph

section SourceRaylessRowCliqueBound

namespace OrdinalRay

open Cardinal Set SimpleGraph
open scoped Cardinal

/-- Finite vertex lists witnessing raylessness project to row lists of size at most κ. -/
theorem row_interaction_small_lists {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) :
    ∃ T : I → Set I, (∀ i, #(T i) ≤ κ) ∧
      ∀ i j, (rowInteraction G).Adj i j → j ∈ T i ∨ i ∈ T j := by
  classical
  obtain ⟨F,cover⟩ := finite_edge_lists_of_rayless G rayless
  let part (i : I) (v : V) : Set I :=
    (fun z : I ×ₗ V => (ofLex z).1) '' (F (toLex (i,v)) : Set (I ×ₗ V))
  let T (i : I) := ⋃ v : V, part i v
  have tsmall (i : I) : #(T i) ≤ κ := by
    apply mk_iUnion_le_infinite_cardinal infinite width
    intro v
    exact Cardinal.mk_image_le.trans
      ((Cardinal.lt_aleph0_iff_set_finite.mpr (F (toLex (i,v))).finite_toSet).le.trans infinite)
  refine ⟨T,tsmall,?_⟩
  rintro i j ⟨_,v,w,adj⟩
  rcases cover _ _ adj with h | h
  · exact Or.inl (Set.mem_iUnion.mpr ⟨v,toLex (j,w),h,rfl⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨w,toLex (i,v),h,rfl⟩)

/-- Bound the size of every clique of interacting rows, allowing arbitrary
degrees in the original rayless graph and singular row widths. -/
theorem interacting_clique_cardinal_bound {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) (J : Set I) (clique : (rowInteraction G).IsClique J) :
    #J ≤ Order.succ κ := by
  obtain ⟨T,tsmall,cover⟩ := row_interaction_small_lists infinite width G rayless
  let S (i : J) : Set J := Subtype.val ⁻¹' T i.val
  have small (i : J) : #(S i) ≤ κ := by
    let e : S i ↪ T i.val := ⟨fun z => ⟨z.val.val,z.property⟩,
      fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun z : T i.val => z.val) eq))⟩
    exact ((Cardinal.le_def _ _).2 ⟨e⟩).trans (tsmall i)
  apply small_pair_lists_cardinal_bound infinite S small
  intro i j ne
  exact cover i j (clique i.property j.property (fun eq => ne (Subtype.ext eq)))

end OrdinalRay

#print axioms OrdinalRay.row_interaction_small_lists
#print axioms OrdinalRay.interacting_clique_cardinal_bound

end SourceRaylessRowCliqueBound

section SourceCountableRowStars

namespace OrdinalRay

open SimpleGraph Set

/-- Every leaf has at most one possible center. The guard chooses which branches to keep. -/
def guardedRowStars {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    SimpleGraph (I ×ₗ Option A) where
  Adj p q :=
    ((ofLex p).2 = none ∧ ∃ t, (ofLex q).2 = some t ∧ owner (ofLex q).1 t = (ofLex p).1 ∧ guard (ofLex p).1 (ofLex q).1) ∨
    ((ofLex q).2 = none ∧ ∃ t, (ofLex p).2 = some t ∧ owner (ofLex p).1 t = (ofLex q).1 ∧ guard (ofLex q).1 (ofLex p).1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨noneAt,t,someAt,_,_⟩ | ⟨noneAt,t,someAt,_,_⟩ <;> cases noneAt.symm.trans someAt⟩

theorem guardedRowStars_rayless {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    ¬ HasRay (guardedRowStars owner guard) := by
  let G := guardedRowStars owner guard
  have leaf {i : I} {n : A} {p : I ×ₗ Option A} (h : G.Adj (toLex (i,some n)) p) :
      p = toLex (owner i n,none) := by
    rcases h with ⟨bad,_⟩ | ⟨center,t,eq,tag,_⟩
    · cases bad
    · have ht : n = t := Option.some.inj eq
      subst t
      apply ofLex.injective
      exact Prod.ext tag.symm center
  rintro ⟨f,inj,edge⟩
  have center (k : ℕ) : (ofLex (f (k+1))).2 = none := by
    cases h : (ofLex (f (k+1))).2 with
    | none => rfl
    | some n =>
      have eq : f (k+1) = toLex ((ofLex (f (k+1))).1,some n) := by
        apply ofLex.injective
        exact Prod.ext rfl h
      have before := leaf (eq ▸ (edge k).symm)
      have after := leaf (eq ▸ edge (k+1))
      exact False.elim ((by omega : k ≠ k+2) (inj (before.trans after.symm)))
  have both := edge 1
  rcases both with ⟨_,t,h,_,_⟩ | ⟨_,t,h,_,_⟩
  · have no := (center 1).symm.trans h
    cases no
  · have no := (center 0).symm.trans h
    cases no

/-- Each owned address in a later row is eligible for its earlier row's star. -/
def earlierRowStars {I A : Type} [LinearOrder I] (owner : I → A → I) :
    SimpleGraph (I ×ₗ Option A) := guardedRowStars owner (· < ·)

theorem earlierRowStars_rayless {I A : Type} [LinearOrder I] (owner : I → A → I) :
    ¬ HasRay (earlierRowStars owner) := guardedRowStars_rayless owner (· < ·)

/-- A separate address for every predecessor suffices to realize all crossings. -/
theorem complete_interactions_of_predecessor_embeddings {I A : Type} [LinearOrder I]
    (encode : ∀ j : I, ∃ e : Set.Iio j → A, Function.Injective e) :
    ∃ G : SimpleGraph (I ×ₗ Option A), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
  classical
  choose e injective using encode
  let owner (j : I) (n : A) := if h : ∃ a : Set.Iio j, e j a = n then h.choose.val else j
  have hit {i j : I} (lt : i < j) : ∃ n : A, owner j n = i := by
    let a : Set.Iio j := ⟨i,lt⟩
    have h : ∃ b : Set.Iio j, e j b = e j a := ⟨a,rfl⟩
    refine ⟨e j a,?_⟩
    unfold owner
    split
    next h' => exact congrArg Subtype.val (injective j h'.choose_spec)
    next no => exact (no h).elim
  let G := earlierRowStars owner
  have joined (i j : I) (lt : i < j) : ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
    obtain ⟨n,hn⟩ := hit lt
    exact ⟨none,some n,Or.inl ⟨rfl,n,rfl,hn,lt⟩⟩
  refine ⟨G,earlierRowStars_rayless owner,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact joined i j lt
  · obtain ⟨x,y,h⟩ := joined j i gt
    exact ⟨y,x,h.symm⟩

/-- Countable predecessor sets suffice to build a rayless graph on countable rows. -/
theorem countable_row_complete_interactions {I : Type} [LinearOrder I]
    (small : ∀ i : I, Countable (Set.Iio i)) :
    ∃ G : SimpleGraph (I ×ₗ Option ℕ), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option ℕ, G.Adj (toLex (i,x)) (toLex (j,y)) :=
  complete_interactions_of_predecessor_embeddings (fun j => (small j).exists_injective_nat)

end OrdinalRay

#print axioms OrdinalRay.guardedRowStars
#print axioms OrdinalRay.guardedRowStars_rayless
#print axioms OrdinalRay.earlierRowStars
#print axioms OrdinalRay.earlierRowStars_rayless
#print axioms OrdinalRay.complete_interactions_of_predecessor_embeddings
#print axioms OrdinalRay.countable_row_complete_interactions

end SourceCountableRowStars

section SourceSuccessorStarRows

namespace OrdinalRay

open Cardinal Ordinal Set
open scoped Cardinal

/-- The successor bound for pairwise interacting rows is attained by a star forest.
The address type has cardinal κ and each row consists of those addresses and a center. -/
theorem successor_rows_complete_interactions (κ : Cardinal.{0}) :
    ∃ G : SimpleGraph ((Order.succ κ).ord.ToType ×ₗ Option κ.ord.ToType), ¬ HasRay G ∧
      ∀ i j : (Order.succ κ).ord.ToType, i ≠ j → ∃ x y : Option κ.ord.ToType,
        G.Adj (toLex (i,x)) (toLex (j,y)) := by
  apply complete_interactions_of_predecessor_embeddings
  intro i
  have size : #((Order.succ κ).ord.ToType) = Order.succ κ := by simp
  have lt : #(Set.Iio i) < Order.succ κ :=
    (Cardinal.mk_Iio_lt i (by change (#((Order.succ κ).ord.ToType)).ord =
      typeLT (Order.succ κ).ord.ToType; simp)).trans_eq size
  have le : #(Set.Iio i) ≤ #(κ.ord.ToType) := by
    simpa only [Cardinal.mk_toType,Cardinal.card_ord] using (Order.lt_succ_iff.mp lt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 le
  exact ⟨e,e.injective⟩

theorem infinite_cardinal_star_row_width {κ : Cardinal.{0}} (infinite : ℵ₀ ≤ κ) :
    #(Option κ.ord.ToType) = κ := by
  rw [Cardinal.mk_option]
  simpa using Cardinal.add_one_eq infinite

end OrdinalRay

#print axioms OrdinalRay.successor_rows_complete_interactions
#print axioms OrdinalRay.infinite_cardinal_star_row_width

end SourceSuccessorStarRows

section SourceCompleteRowInteractions

namespace OrdinalRay

open Cardinal SimpleGraph Set
open scoped Cardinal

/-- Exact criterion for realizing all crossings on rows of a prescribed
infinite cardinal size, with arbitrary fixed index and vertex types. -/
theorem rayless_complete_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∃ G : SimpleGraph (I ×ₗ V), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : V, G.Adj (toLex (i,x)) (toLex (j,y))) ↔
      #I ≤ Order.succ (#V) := by
  classical
  constructor
  · rintro ⟨G,rayless,cross⟩
    have clique : (rowInteraction G).IsClique Set.univ := by
      intro i _ j _ ne
      exact ⟨ne,cross i j ne⟩
    simpa only [Cardinal.mk_univ] using
      interacting_clique_cardinal_bound infinite le_rfl G rayless Set.univ clique
  · intro bound
    let κ := #V
    let U := (Order.succ κ).ord.ToType
    let A := Option κ.ord.ToType
    have ucard : #U = Order.succ κ := by simp [U]
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (bound.trans ucard.ge)
    obtain ⟨d⟩ : Nonempty (V ≃ A) := Cardinal.eq.mp
      (infinite_cardinal_star_row_width infinite).symm
    obtain ⟨H,rayless,cross⟩ := successor_rows_complete_interactions κ
    let f (z : I ×ₗ V) : U ×ₗ A := toLex (e (ofLex z).1,d (ofLex z).2)
    have inj : Function.Injective f := by
      intro x y eq
      apply ofLex.injective
      exact Prod.ext (e.injective (congrArg (fun z : U ×ₗ A => (ofLex z).1) eq))
        (d.injective (congrArg (fun z : U ×ₗ A => (ofLex z).2) eq))
    refine ⟨H.comap f,?_,?_⟩
    · rintro ⟨p,distinct,edges⟩
      exact rayless ⟨f ∘ p,inj.comp distinct,edges⟩
    · intro i j ne
      obtain ⟨x,y,edge⟩ := cross (e i) (e j) (fun eq => ne (e.injective eq))
      refine ⟨d.symm x,d.symm y,?_⟩
      change H.Adj (toLex (e i,d (d.symm x))) (toLex (e j,d (d.symm y)))
      simpa only [Equiv.apply_symm_apply] using edge

end OrdinalRay

#print axioms OrdinalRay.rayless_complete_rows_iff

end SourceCompleteRowInteractions

section SourceRowFreeFamilies

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Above the successor of the infinite row width, every prescribed family
contains its full cardinality of pairwise noninteracting rows. The prescribed
family may have singular cardinality of arbitrarily small cofinality. -/
theorem noninteracting_rows_above_successor {I V : Type} {κ : Cardinal.{0}}
    (infinite : ℵ₀ ≤ κ) (width : #V ≤ κ) (G : SimpleGraph (I ×ₗ V))
    (rayless : ¬ HasRay G) (J : Set I) (big : Order.succ κ < #J) :
    ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S := by
  classical
  obtain ⟨T, small, cover⟩ := row_interaction_small_lists infinite width G rayless
  let O := (#J).ord.ToType
  have cardO : #O = #J := by simp [O]
  let e : O ≃ J := (Cardinal.eq.mp cardO).some
  let q : O ↪ I := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let F (x : O) : Set O := q ⁻¹' T (q x)
  have narrow (x : O) : #(F x) ≤ κ := by
    let t : F x ↪ T (q x) := ⟨fun y => ⟨q y.val, y.property⟩,
      fun a b h => Subtype.ext (q.injective (congrArg (fun z : T (q x) => z.val) h))⟩
    exact (Cardinal.mk_le_of_injective t.injective).trans (small _)
  obtain ⟨A, full, free⟩ := hajnal_free_set_bounded κ (#J) infinite big cardO.ge F narrow
  have sub : q '' A ⊆ J := by
    rintro _ ⟨x, _, rfl⟩
    exact (e x).property
  refine ⟨q '' A, sub, le_antisymm (Cardinal.mk_le_mk_of_subset sub)
    (full.trans_eq (Cardinal.mk_image_eq q.injective).symm), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ distinct edge
  have ne : x ≠ y := fun h => distinct (congrArg q h)
  rcases cover _ _ edge with h | h
  · exact free x hx y hy ne h
  · exact free y hy x hx ne.symm h

end OrdinalRay

#print axioms OrdinalRay.noninteracting_rows_above_successor

end SourceRowFreeFamilies

section SourceRowFreeThreshold

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Exact threshold for a full-cardinality independent family of whole rows in
every rayless graph on the prescribed product, including empty and singleton
index types. At the successor itself a complete row interaction is realizable. -/
theorem full_noninteracting_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) :
    (∀ G : SimpleGraph (I ×ₗ V), ¬ HasRay G →
      ∃ S : Set I, #S = #I ∧ (rowInteraction G).IsIndepSet S) ↔
    #I ≤ 1 ∨ Order.succ (#V) < #I := by
  classical
  constructor
  · intro force
    by_cases big : Order.succ (#V) < #I
    · exact Or.inr big
    left
    obtain ⟨G, rayless, cross⟩ := (rayless_complete_rows_iff (I := I) infinite).2
      (le_of_not_gt big)
    obtain ⟨S, full, independent⟩ := force G rayless
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    exact independent hi hj ne ⟨ne, cross i j ne⟩
  · rintro (tiny | big) G rayless
    · have small : #(Set.univ : Set I) ≤ 1 := by simpa using tiny
      have sub := Cardinal.mk_le_one_iff_set_subsingleton.mp small
      exact ⟨Set.univ, Cardinal.mk_univ, fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · obtain ⟨S, _, full, independent⟩ := noninteracting_rows_above_successor
        infinite le_rfl G rayless Set.univ (by simpa using big)
      exact ⟨S, by simpa using full, independent⟩

end OrdinalRay

#print axioms OrdinalRay.full_noninteracting_rows_iff

end SourceRowFreeThreshold


section SourcePrescribedRowThreshold

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Extending a graph by isolated vertices preserves raylessness. -/
theorem rayless_map_embedding {X Y : Type} (e : X ↪ Y) (G : SimpleGraph X)
    (rayless : ¬ HasRay G) : ¬ HasRay (G.map e) := by
  classical
  rintro ⟨p, inj, step⟩
  have lift (n : ℕ) : ∃ x, e x = p n := by
    obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
    exact ⟨x, hx⟩
  choose q hq using lift
  refine rayless ⟨q, fun i j eq => inj ((hq i).symm.trans ((congrArg e eq).trans (hq j))), ?_⟩
  intro n
  obtain ⟨x, y, edge, hx, hy⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
  rwa [← e.injective (hx.trans (hq n).symm), ← e.injective (hy.trans (hq (n + 1)).symm)]

/-- The exact whole-row threshold localizes to a preassigned family J, no
matter how many other rows the ambient set has. -/
theorem full_prescribed_noninteracting_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) (J : Set I) :
    (∀ G : SimpleGraph (I ×ₗ V), ¬ HasRay G →
      ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S) ↔
    #J ≤ 1 ∨ Order.succ (#V) < #J := by
  classical
  constructor
  · intro force
    by_cases big : Order.succ (#V) < #J
    · exact Or.inr big
    left
    obtain ⟨H, rayless, cross⟩ := (rayless_complete_rows_iff (I := J) infinite).2
      (le_of_not_gt big)
    let e : (J ×ₗ V) ↪ (I ×ₗ V) :=
      ⟨fun z => toLex ((ofLex z).1.val, (ofLex z).2), by
        intro x y eq
        exact ofLex.injective (Prod.ext
          (Subtype.ext (congrArg (fun z : I ×ₗ V => (ofLex z).1) eq))
          (congrArg (fun z : I ×ₗ V => (ofLex z).2) eq))⟩
    obtain ⟨S, sub, full, independent⟩ := force (H.map e) (rayless_map_embedding e H rayless)
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    let a : J := ⟨i, sub hi⟩
    let b : J := ⟨j, sub hj⟩
    obtain ⟨x,y,edge⟩ := cross a b (fun eq => ne (congrArg Subtype.val eq))
    exact independent hi hj ne ⟨ne, x, y, (SimpleGraph.map_adj e H _ _).mpr
      ⟨toLex (a,x), toLex (b,y), edge, rfl, rfl⟩⟩
  · rintro (tiny | big) G rayless
    · have sub := Cardinal.mk_le_one_iff_set_subsingleton.mp tiny
      exact ⟨J, Subset.rfl, rfl, fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · exact noninteracting_rows_above_successor infinite le_rfl G rayless J big

end OrdinalRay

#print axioms OrdinalRay.rayless_map_embedding
#print axioms OrdinalRay.full_prescribed_noninteracting_rows_iff

end SourcePrescribedRowThreshold
