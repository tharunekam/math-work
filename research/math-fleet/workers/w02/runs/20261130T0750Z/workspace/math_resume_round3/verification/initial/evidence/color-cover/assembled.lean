import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Color-cover extensions of simple graphs

The vertex type is V ⊕ Option J. Originals are Sum.inl v, clones
are Sum.inr (some j), and Sum.inr none is the apex.

Original-original adjacency is inherited from G. Clone j is adjacent
exactly to the originals in I j and to the apex. Clones are pairwise
nonadjacent, and the apex has no original neighbors.

The coloring equivalences include arbitrary vertex types, clone types,
palettes, and neighborhoods, including empty palettes and clone types.
Triangle-freeness is characterized separately.

These are research helpers. They do not prove the uniform adjacent-ratio
bound in Erdos1013 R2.H2 or the minimum-cover recurrence.
-/

universe u v w

namespace MathFleetColorCover

variable {V : Type u} {J : Type v}

/-- Adjacency for the color-cover extension. -/
def extensionAdj (G : SimpleGraph V) (I : J → Set V) :
    (V ⊕ Option J) → (V ⊕ Option J) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr (some j) => x ∈ I j
  | Sum.inr (some j), Sum.inl x => x ∈ I j
  | Sum.inr (some _), Sum.inr none => True
  | Sum.inr none, Sum.inr (some _) => True
  | _, _ => False

/-- The graph obtained by adding independent clones and one apex. -/
def extension (G : SimpleGraph V) (I : J → Set V) :
    SimpleGraph (V ⊕ Option J) where
  Adj := extensionAdj G I
  symm := ⟨by
    intro x y h
    rcases x with x | (_ | i)
    · rcases y with y | (_ | j)
      · exact G.adj_symm h
      · exact False.elim h
      · exact h
    · rcases y with y | (_ | j)
      · exact False.elim h
      · exact False.elim h
      · trivial
    · rcases y with y | (_ | j)
      · exact h
      · trivial
      · exact False.elim h
    ⟩
  loopless := ⟨by
    rintro (x | (_ | j)) h
    · exact G.loopless.irrefl x h
    · exact h
    · exact h
    ⟩

/-- Assemble original, clone, and apex colors into one function. -/
def extensionColor {α : Type w}
    (c : V → α) (d : J → α) (a : α) :
    V ⊕ Option J → α
  | Sum.inl x => c x
  | Sum.inr none => a
  | Sum.inr (some j) => d j

/-- Restrict a coloring of the extension to the original vertices. -/
def restrictColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (C : (extension G I).Coloring α) :
    G.Coloring α :=
  SimpleGraph.Coloring.mk (fun x => C (Sum.inl x)) (by
    intro x y h
    exact C.valid
      (show (extension G I).Adj (Sum.inl x) (Sum.inl y) from h))

/-- Construct a coloring from permissible clone and apex colors. -/
def extendColoring (G : SimpleGraph V) (I : J → Set V)
    {α : Type w} (c : G.Coloring α) (d : J → α) (a : α)
    (hA : ∀ j : J, d j ≠ a)
    (hI : ∀ j : J, ∀ x : V, x ∈ I j → c x ≠ d j) :
    (extension G I).Coloring α :=
  SimpleGraph.Coloring.mk (extensionColor c d a) (by
    rintro (x | (_ | i)) (y | (_ | j)) h
    · exact c.valid h
    · exact False.elim h
    · exact hI j x h
    · exact False.elim h
    · exact False.elim h
    · exact (hA j).symm
    · exact (hI i y h).symm
    · exact hA i
    · exact False.elim h)

/--
An extension coloring is equivalent to a proper base coloring,
an apex color, and an available color for every clone.
No finiteness or independence assumptions are needed.
-/
theorem coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    Nonempty ((extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α,
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
  constructor
  · rintro ⟨C⟩
    refine ⟨restrictColoring G I C, C (Sum.inr none), ?_⟩
    intro j
    refine ⟨C (Sum.inr (some j)), ?_, ?_⟩
    · exact C.valid
        (show (extension G I).Adj
          (Sum.inr (some j)) (Sum.inr none) from trivial)
    · intro x hx
      exact C.valid
        (show (extension G I).Adj
          (Sum.inl x) (Sum.inr (some j)) from hx)
  · rintro ⟨c, a, h⟩
    let d : J → α := fun j => Classical.choose (h j)
    refine ⟨extendColoring G I c d a ?_ ?_⟩
    · intro j
      exact (Classical.choose_spec (h j)).1
    · intro j x hx
      exact (Classical.choose_spec (h j)).2 x hx

/-- Exact noncolorability criterion for an arbitrary palette. -/
theorem not_coloring_exists_iff
    (G : SimpleGraph V) (I : J → Set V) (α : Type w) :
    ¬ Nonempty ((extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α,
        ∃ j : J, ∀ b : α, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  classical
  constructor
  · intro h c a
    by_contra hmiss
    have havailable :
        ∀ j : J, ∃ b : α,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b := by
      intro j
      by_contra hnone
      apply hmiss
      refine ⟨j, ?_⟩
      intro b hb
      by_contra hnohit
      apply hnone
      refine ⟨b, hb, ?_⟩
      intro x hx hcx
      exact hnohit ⟨x, hx, hcx⟩
    exact h ((coloring_exists_iff G I α).mpr ⟨c, a, havailable⟩)
  · intro h hC
    rcases (coloring_exists_iff G I α).mp hC with ⟨c, a, havailable⟩
    obtain ⟨j, hj⟩ := h c a
    obtain ⟨b, hba, hb⟩ := havailable j
    obtain ⟨x, hx, hcx⟩ := hj b hba
    exact hb x hx hcx

/-- The finite-palette specialization of the coloring criterion. -/
theorem colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    (extension G I).Colorable k ↔
      ∃ c : G.Coloring (Fin k), ∃ a : Fin k,
        ∀ j : J, ∃ b : Fin k,
          b ≠ a ∧ ∀ x : V, x ∈ I j → c x ≠ b :=
  coloring_exists_iff G I (Fin k)

/-- The exact finite color-cover criterion. -/
theorem not_colorable_iff
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) :
    ¬ (extension G I).Colorable k ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b :=
  not_coloring_exists_iff G I (Fin k)

/-- One extra color suffices when the original palette is nonempty. -/
theorem colorable_succ
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).Colorable (k + 1) := by
  rcases hc with ⟨c⟩
  let c' : G.Coloring (Fin (k + 1)) :=
    SimpleGraph.Coloring.mk (fun x => (c x).castSucc) (by
      intro x y h hEq
      exact c.valid h (Fin.castSucc_injective k hEq))
  let a : Fin k := ⟨0, hk⟩
  refine ⟨extendColoring G I c' (fun _ => Fin.last k) a.castSucc ?_ ?_⟩
  · intro j
    exact (Fin.castSucc_lt_last a).ne'
  · intro j x hx
    exact (Fin.castSucc_lt_last (c x)).ne

/-- The cover criterion characterizes chromatic number k+1. -/
theorem chromaticNumber_eq_succ_iff
    (G : SimpleGraph V) (I : J → Set V)
    {k : ℕ} (hk : 0 < k) (hc : G.Colorable k) :
    (extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
        ∃ j : J, ∀ b : Fin k, b ≠ a →
          ∃ x : V, x ∈ I j ∧ c x = b := by
  rw [SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable]
  constructor
  · intro h
    exact (not_colorable_iff G I k).mp h.2
  · intro h
    exact ⟨colorable_succ G I hk hc, (not_colorable_iff G I k).mpr h⟩

/-- Independent clone neighborhoods preserve triangle-freeness. -/
theorem cliqueFree_three
    (G : SimpleGraph V) (I : J → Set V)
    (hG : G.CliqueFree 3)
    (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (extension G I).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
    SimpleGraph.is3Clique_iff.mp hs
  rcases x with x | (_ | i) <;>
    rcases y with y | (_ | j) <;>
      rcases z with z | (_ | l) <;>
        simp only [extension, extensionAdj] at hxy hxz hyz
  · exact hG {x, y, z}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  · exact hI l hxz hyz (G.ne_of_adj hxy) hxy
  · exact hI j hxy hyz (G.ne_of_adj hxz) hxz
  · exact hI i hxy hxz (G.ne_of_adj hyz) hyz

/-- Triangle-freeness is exactly characterized by the base and neighborhoods. -/
theorem cliqueFree_three_iff
    (G : SimpleGraph V) (I : J → Set V) :
    (extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) := by
  classical
  constructor
  · intro h
    constructor
    · intro s hs
      obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
        SimpleGraph.is3Clique_iff.mp hs
      exact h {Sum.inl x, Sum.inl y, Sum.inl z}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
    · intro j x hx y hy hne hxy
      exact h {Sum.inl x, Sum.inl y, Sum.inr (some j)}
        (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hx, hy⟩)
  · rintro ⟨hG, hI⟩
    exact cliqueFree_three G I hG hI

end MathFleetColorCover


/-!
# Reverse color-cover decomposition around a vertex

The originals lie outside the chosen vertex's closed neighborhood,
the clones are its neighbors, and the apex is that vertex.
An independent neighborhood gives an exact graph isomorphism.
The partition and cardinal identity need no independence assumption.
The chromatic bridge explicitly assumes colorability after vertex deletion.
-/

namespace MathFleetColorCover

universe u_d

variable {V : Type u_d}

/-- Original vertices outside the closed neighborhood. -/
abbrev OriginalAt (G : SimpleGraph V) (a : V) : Type u_d :=
  {x : V // x ≠ a ∧ ¬ G.Adj a x}

/-- Clone vertices are the neighbors of the apex. -/
abbrev CloneAt (G : SimpleGraph V) (a : V) : Type u_d :=
  {x : V // G.Adj a x}

/-- The base induced outside the closed neighborhood. -/
def baseAt (G : SimpleGraph V) (a : V) :
    SimpleGraph (OriginalAt G a) :=
  G.comap (fun x : OriginalAt G a => x.val)

/-- The original neighbors of each clone. -/
def neighborhoodsAt (G : SimpleGraph V) (a : V) :
    CloneAt G a → Set (OriginalAt G a) :=
  fun j => {x | G.Adj x.val j.val}

/-- The canonical map from the partition to the original vertices. -/
def vertexForwardAt (G : SimpleGraph V) (a : V) :
    OriginalAt G a ⊕ Option (CloneAt G a) → V
  | Sum.inl x => x.val
  | Sum.inr none => a
  | Sum.inr (some j) => j.val

/-- Classify a vertex as apex, clone, or original, in that order. -/
noncomputable def vertexInverseAt (G : SimpleGraph V) (a : V) :
    V → OriginalAt G a ⊕ Option (CloneAt G a) := by
  classical
  exact fun x =>
    if hx : x = a then
      Sum.inr none
    else if ha : G.Adj a x then
      Sum.inr (some ⟨x, ha⟩)
    else
      Sum.inl ⟨x, hx, ha⟩

/-- The vertex partition is an equivalence for every graph. -/
noncomputable def vertexEquivAt (G : SimpleGraph V) (a : V) :
    (OriginalAt G a ⊕ Option (CloneAt G a)) ≃ V where
  toFun := vertexForwardAt G a
  invFun := vertexInverseAt G a
  left_inv := by
    rintro (x | (_ | j))
    · simp [vertexForwardAt, vertexInverseAt,
        x.property.1, x.property.2]
    · simp [vertexForwardAt, vertexInverseAt]
    · simp [vertexForwardAt, vertexInverseAt,
        (G.ne_of_adj j.property).symm, j.property]
  right_inv := by
    intro x
    by_cases hx : x = a
    · subst x
      simp [vertexInverseAt, vertexForwardAt]
    · by_cases ha : G.Adj a x
      · simp [vertexInverseAt, vertexForwardAt, hx, ha]
      · simp [vertexInverseAt, vertexForwardAt, hx, ha]

/-- An independent neighborhood makes the partition a graph isomorphism. -/
noncomputable def decompositionIso
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    extension (baseAt G a) (neighborhoodsAt G a) ≃g G where
  toEquiv := vertexEquivAt G a
  map_rel_iff' := by
    intro x y
    change
      G.Adj (vertexForwardAt G a x) (vertexForwardAt G a y) ↔
        (extension (baseAt G a) (neighborhoodsAt G a)).Adj x y
    rcases x with x | (_ | i)
    · rcases y with y | (_ | j)
      · change G.Adj x.val y.val ↔ G.Adj x.val y.val
        rfl
      · change G.Adj x.val a ↔ False
        exact ⟨fun h => x.property.2 h.symm, False.elim⟩
      · change G.Adj x.val j.val ↔ G.Adj x.val j.val
        rfl
    · rcases y with y | (_ | j)
      · change G.Adj a y.val ↔ False
        exact ⟨fun h => y.property.2 h, False.elim⟩
      · change G.Adj a a ↔ False
        exact ⟨fun h => G.loopless.irrefl a h, False.elim⟩
      · change G.Adj a j.val ↔ True
        exact ⟨fun _ => trivial, fun _ => j.property⟩
    · rcases y with y | (_ | j)
      · change G.Adj i.val y.val ↔ G.Adj y.val i.val
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · change G.Adj i.val a ↔ True
        exact ⟨fun _ => trivial, fun _ => i.property.symm⟩
      · change G.Adj i.val j.val ↔ False
        exact ⟨
          fun h => hN i.property j.property (G.ne_of_adj h) h,
          False.elim⟩

/-- Every graph with an independent apex neighborhood has the decomposition. -/
theorem decomposition_iso
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    Nonempty
      (extension (baseAt G a) (neighborhoodsAt G a) ≃g G) :=
  ⟨decompositionIso G a hN⟩

/-- Transport the available-color criterion to the original graph. -/
theorem colorable_at_iff
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : ℕ) :
    G.Colorable k ↔
      ∃ c : (baseAt G a).Coloring (Fin k), ∃ b : Fin k,
        ∀ j : CloneAt G a, ∃ d : Fin k,
          d ≠ b ∧
            ∀ x : OriginalAt G a,
              x ∈ neighborhoodsAt G a j → c x ≠ d := by
  exact
    (SimpleGraph.colorable_congr (decompositionIso G a hN)).symm.trans
      (colorable_iff (baseAt G a) (neighborhoodsAt G a) k)

/-- Transport the exact cover condition to the original graph. -/
theorem not_colorable_at_iff
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : ℕ) :
    ¬ G.Colorable k ↔
      ∀ c : (baseAt G a).Coloring (Fin k), ∀ b : Fin k,
        ∃ j : CloneAt G a, ∀ d : Fin k, d ≠ b →
          ∃ x : OriginalAt G a,
            x ∈ neighborhoodsAt G a j ∧ c x = d := by
  constructor
  · intro h
    apply (not_colorable_iff (baseAt G a) (neighborhoodsAt G a) k).mp
    intro hExtension
    exact h
      ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mp
        hExtension)
  · intro h hColorable
    exact
      (not_colorable_iff (baseAt G a) (neighborhoodsAt G a) k).mpr h
        ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mpr
          hColorable)

/-- Exact finite cardinal bookkeeping, without independence assumptions. -/
theorem card_decomposition
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    [Fintype (OriginalAt G a)]
    [Fintype (CloneAt G a)] :
    Fintype.card V =
      Fintype.card (OriginalAt G a) +
        Fintype.card (CloneAt G a) + 1 := by
  simpa only [Fintype.card_sum, Fintype.card_option, Nat.add_assoc] using
    (Fintype.card_congr (vertexEquivAt G a)).symm

/--
The closed-neighborhood complement has chromatic number k+1 when
the full graph is not (k+1)-colorable, deletion of the apex is
(k+1)-colorable, its neighborhood is independent, and k is positive.
-/
theorem base_chromaticNumber_eq_of_vertex_critical
    (G : SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : ℕ} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  have hbase : (baseAt G a).Colorable (k + 1) := by
    rcases hdelete with ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x : OriginalAt G a => c ⟨x.val, x.property.1⟩) ?_⟩
    intro x y h
    exact c.valid h
  have hnotbase : ¬ (baseAt G a).Colorable k := by
    intro hc
    have hExtension :
        (extension (baseAt G a) (neighborhoodsAt G a)).Colorable
          (k + 1) :=
      colorable_succ (baseAt G a) (neighborhoodsAt G a) hk hc
    exact hG
      ((SimpleGraph.colorable_congr (decompositionIso G a hN)).mp
        hExtension)
  exact
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨hbase, hnotbase⟩

end MathFleetColorCover


/-!
# Extracting vertex criticality from finite order minimality

The minimality hypothesis below is explicit: every triangle-free
graph on a strictly smaller finite vertex set is colorable with
the stated palette.

This is not identified with minimality in `Erdos1013.h3`.
That correspondence remains a separate obligation.
-/

namespace MathFleetColorCover

universe u_m

variable {V : Type u_m}

/--
Strict finite order minimality supplies a coloring after deletion
of any specified vertex.

The hypothesis says that every triangle-free graph on `Fin n`
with `n < card V` is `k`-colorable. No noncolorability assumption
on `G` itself is needed for this implication.
-/
theorem deletion_colorable_of_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    (k : ℕ)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k := by
  classical
  let D : SimpleGraph {x : V // x ≠ a} :=
    G.induce {x : V | x ≠ a}
  let n : ℕ := Fintype.card {x : V // x ≠ a}
  let H : SimpleGraph (Fin n) := D.overFin (n := n) rfl
  let e : D ≃g H := D.overFinIso (n := n) rfl
  have hn : n < Fintype.card V :=
    Fintype.card_subtype_lt
      (p := fun x : V => x ≠ a) (x := a) (fun h => h rfl)
  have hD : D.CliqueFree 3 := by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
      SimpleGraph.is3Clique_iff.mp hs
    exact htriangle {x.val, y.val, z.val}
      (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
  have hH : H.CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap ⟨e.symm.toCopy⟩ hD
  have hHcolor : H.Colorable k := hsmall n hn H hH
  exact (SimpleGraph.colorable_congr e).mpr hHcolor

/--
For a finite triangle-free graph that is not `(k+1)`-colorable
but whose strictly smaller triangle-free graphs are all
`(k+1)`-colorable, deleting any closed neighborhood leaves
a base with chromatic number exactly `k+1`, provided `k>0`.

The graph's strict order minimality is retained as an explicit
hypothesis. No catalog minimum or asymptotic statement is assumed
to satisfy it.
-/
theorem base_chromaticNumber_eq_of_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  exact
    base_chromaticNumber_eq_of_vertex_critical G a
      (G.isIndepSet_neighborSet_of_triangleFree htriangle a)
      hk hnot
      (deletion_colorable_of_order_minimality G a
        (k + 1) htriangle hsmall)

end MathFleetColorCover


/-!
# Exact chromatic extraction and finite order minimality

The prefix construction and one-step coloring argument are adapted
from the accepted repository proof
`proofs/Erdos1013.erdos_1013.parts.ii.R2.H1.lean`,
Git blob `37eb99e44530cb498595f9499bad56b0913eef81`.

A graph that is not `k`-colorable, for `k >= 1`, has an edge-subgraph
on the same finite vertex set with chromatic number exactly `k+1`.
Take the first vertex prefix that ceases to be `k`-colorable.
Its predecessor is `k`-colorable, and adding one vertex's edges
requires at most one extra color.

Consequently, a lower order bound for triangle-free graphs of
exact chromatic number `k+1` rules out every smaller triangle-free
graph that is not `k`-colorable.

No catalog theorem is imported or assumed here.
-/

namespace MathFleetColorCover

/--
Keep precisely the edges whose two endpoint indices are below `j`.
All vertices remain present, including isolated vertices outside
the prefix.
-/
def chromaticPrefix {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ x.val < j ∧ y.val < j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

/--
A finite graph that is not `k`-colorable, for `k >= 1`, contains
an edge-subgraph on the same vertices of exact chromatic number
`k+1`.
-/
theorem exists_exact_successor_subgraph
    {n : ℕ} (G : SimpleGraph (Fin n))
    (k : ℕ) (hk : 1 ≤ k) (hnot : ¬ G.Colorable k) :
    ∃ H : SimpleGraph (Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 := by
  classical
  have hprefix_le : ∀ j : ℕ, chromaticPrefix G j ≤ G := by
    intro j x y h
    exact h.1
  have hprefix_end : chromaticPrefix G n = G := by
    ext x y
    change
      (G.Adj x y ∧ x.val < n ∧ y.val < n) ↔ G.Adj x y
    exact ⟨fun h => h.1, fun h => ⟨h, x.isLt, y.isLt⟩⟩
  have hzero_one : (chromaticPrefix G 0).Colorable 1 := by
    refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
    intro x y h
    exact False.elim ((Nat.not_lt_zero x.val) h.2.1)
  have hzero : (chromaticPrefix G 0).Colorable k :=
    SimpleGraph.Colorable.mono hk hzero_one
  have hstep :
      ∀ j : ℕ, (chromaticPrefix G j).Colorable k →
        (chromaticPrefix G (j + 1)).Colorable (k + 1) := by
    intro j h
    rcases h with ⟨C⟩
    refine ⟨SimpleGraph.Coloring.mk
      (fun x =>
        if x.val = j then Fin.last k else (C x).castSucc) ?_⟩
    intro x y hxy
    obtain ⟨hG, hx, hy⟩ := hxy
    by_cases hx' : x.val = j
    · by_cases hy' : y.val = j
      · exact False.elim
          ((G.ne_of_adj hG) (Fin.ext (hx'.trans hy'.symm)))
      · rw [if_pos hx', if_neg hy']
        exact (Fin.castSucc_lt_last _).ne'
    · by_cases hy' : y.val = j
      · rw [if_neg hx', if_pos hy']
        exact (Fin.castSucc_lt_last _).ne
      · rw [if_neg hx', if_neg hy']
        intro heq
        exact C.valid
          (show (chromaticPrefix G j).Adj x y from
            ⟨hG,
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hx) hx',
              Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hy) hy'⟩)
          (Fin.castSucc_injective k heq)
  have hex : ∃ j : ℕ, ¬ (chromaticPrefix G j).Colorable k := by
    refine ⟨n, ?_⟩
    simpa only [hprefix_end] using hnot
  let j : ℕ := Nat.find hex
  have hj : ¬ (chromaticPrefix G j).Colorable k :=
    Nat.find_spec hex
  have hj_ne_zero : j ≠ 0 := by
    intro h
    apply hj
    simpa only [h] using hzero
  have hj_pos : 0 < j := Nat.pos_of_ne_zero hj_ne_zero
  have hprevious : (chromaticPrefix G (j - 1)).Colorable k := by
    by_contra hp
    exact Nat.find_min hex
      (show j - 1 < Nat.find hex from
        Nat.sub_lt hj_pos Nat.zero_lt_one) hp
  have hcurrent : (chromaticPrefix G j).Colorable (k + 1) := by
    simpa only [Nat.sub_add_cancel hj_pos] using
      hstep (j - 1) hprevious
  refine ⟨chromaticPrefix G j, hprefix_le j, ?_⟩
  exact
    SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨hcurrent, hj⟩

/--
A lower order bound for exact `(k+1)`-chromatic triangle-free graphs
implies that every smaller triangle-free graph is `k`-colorable.

The bound need not be attained for this implication.
-/
theorem smaller_colorable_of_exact_order_bound
    (k M : ℕ) (hk : 1 ≤ k)
    (hbound :
      ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 →
            M ≤ n) :
    ∀ n : ℕ, n < M →
      ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 → H.Colorable k := by
  classical
  intro n hn H htriangle
  by_contra hnot
  obtain ⟨K, hKH, hKchromatic⟩ :=
    exists_exact_successor_subgraph H k hk hnot
  have hM : M ≤ n :=
    hbound n K (htriangle.anti hKH) hKchromatic
  exact (not_lt_of_ge hM) hn

universe u_e

variable {V : Type u_e}

/--
Exact order minimality at chromatic number `k+2` supplies the
strict smaller-order colorability premise needed by the reverse
decomposition.

Together with noncolorability of `G` in `k+1` colors, this proves
that its closed-neighborhood complement has chromatic number
exactly `k+1`.

The exact successor `k+2` in the order hypothesis is written as
`((k+1 : Nat) : ENat) + 1` to match the extraction theorem directly.
-/
theorem base_chromaticNumber_eq_of_exact_order_minimality
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : ℕ, ∀ H : SimpleGraph (Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 →
            Fintype.card V ≤ n) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  have hsmall :
      ∀ n : ℕ, n < Fintype.card V →
        ∀ H : SimpleGraph (Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1) :=
    smaller_colorable_of_exact_order_bound
      (k + 1) (Fintype.card V) (Nat.succ_pos k) hbound
  exact
    base_chromaticNumber_eq_of_order_minimality
      G a hk htriangle hnot hsmall

end MathFleetColorCover


/-!
# The literal finite chromatic minimum

This corollary states the finite minimum directly in its hypothesis.
It introduces no renamed copy of the catalog's `h3` function.

Correspondence with the separately pinned catalog declaration is
a source-identity observation. This file does not import or invoke
that declaration.
-/

namespace MathFleetColorCover

universe u_l

variable {V : Type u_l}

/--
For a triangle-free graph whose order is the literal minimum
order of a triangle-free graph of chromatic number `k+2`,
noncolorability in `k+1` colors implies that the complement
of every closed neighborhood has chromatic number `k+1`,
provided `k>0`.

All graph, palette, positivity, and minimum hypotheses are
explicit. The cardinal minimum is written directly as a
natural-number infimum.
-/
theorem base_chromaticNumber_eq_of_literal_minimum
    (G : SimpleGraph V) (a : V)
    [Fintype V]
    {k : ℕ} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      Fintype.card V =
        sInf {n : ℕ |
          ∃ H : SimpleGraph (Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}) :
    (baseAt G a).chromaticNumber = (k : ℕ∞) + 1 := by
  apply
    base_chromaticNumber_eq_of_exact_order_minimality
      G a hk htriangle hnot
  intro n H hH hchromatic
  rw [horder]
  exact Nat.sInf_le ⟨H, hH, hchromatic⟩

end MathFleetColorCover


namespace MathFleetColorCover

universe u_next

/-- An optimal finite coloring cannot omit a color after independent recoloring. -/
theorem full_neighborhood_cover
    {V : Type u_next} (G : SimpleGraph V) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
      ∃ j : V, ∀ b : Fin k, b ≠ a →
        ∃ x : V, x ∈ G.neighborSet j ∧ c x = b := by
  classical
  intro c a
  by_contra hmiss
  have havailable :
      ∀ j : V, ∃ b : Fin k,
        b ≠ a ∧ ∀ x : V, x ∈ G.neighborSet j → c x ≠ b := by
    intro j
    by_contra hnone
    apply hmiss
    refine ⟨j, ?_⟩
    intro b hb
    by_contra hnohit
    apply hnone
    refine ⟨b, hb, ?_⟩
    intro x hx hcx
    exact hnohit ⟨x, hx, hcx⟩
  let d : V → Fin k := fun j => Classical.choose (havailable j)
  have hda (j : V) : d j ≠ a := (Classical.choose_spec (havailable j)).1
  have hd (j x : V) (hx : x ∈ G.neighborSet j) : c x ≠ d j :=
    (Classical.choose_spec (havailable j)).2 x hx
  let recolor : V → Fin k := fun x => if c x = a then d x else c x
  have hvalid : ∀ {x y : V}, G.Adj x y → recolor x ≠ recolor y := by
    intro x y hxy
    by_cases hx : c x = a
    · by_cases hy : c y = a
      · exact ((c.valid hxy) (hx.trans hy.symm)).elim
      · simpa only [recolor, if_pos hx, if_neg hy] using
          (hd x y (show y ∈ G.neighborSet x from hxy)).symm
    · by_cases hy : c y = a
      · simpa only [recolor, if_neg hx, if_pos hy] using
          hd y x (show x ∈ G.neighborSet y from hxy.symm)
      · simpa only [recolor, if_neg hx, if_neg hy] using c.valid hxy
  let C : G.Coloring (Fin k) := SimpleGraph.Coloring.mk recolor hvalid
  have hsurj : Function.Surjective C :=
    (SimpleGraph.chromaticNumber_eq_iff_forall_surjective
      (show G.Colorable k from ⟨c⟩)).mp hchromatic C
  obtain ⟨x, hx⟩ := hsurj a
  change recolor x = a at hx
  by_cases hc : c x = a
  · exact hda x (by simpa only [recolor, if_pos hc] using hx)
  · exact hc (by simpa only [recolor, if_neg hc] using hx)

/-- Full-neighborhood cloning raises a finite positive chromatic number by one. -/
theorem full_neighborhood_extension
    {V : Type u_next} (G : SimpleGraph V) {k : ℕ}
    (hk : 0 < k) (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (extension G (fun v : V => G.neighborSet v)).chromaticNumber =
      (k : ℕ∞) + 1 := by
  have hc : G.Colorable k :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mp hchromatic.le
  exact (chromaticNumber_eq_succ_iff G (fun v : V => G.neighborSet v) hk hc).mpr
    (full_neighborhood_cover G hchromatic)

/-- Palette-explicit cover condition used by the already checked extension theorem. -/
def Covers {V : Type u_next} {J : Type*}
    (G : SimpleGraph V) (I : J → Set V) (k : ℕ) : Prop :=
  ∀ c : G.Coloring (Fin k), ∀ a : Fin k,
    ∃ j : J, ∀ b : Fin k, b ≠ a →
      ∃ x : V, x ∈ I j ∧ c x = b

/-- Reindexing a cover along a surjection retains all witnesses. -/
theorem covers_reindex
    {V : Type u_next} {J L : Type*} (G : SimpleGraph V)
    (I : J → Set V) {k : ℕ} (hI : Covers G I k)
    (f : L → J) (hf : Function.Surjective f) :
    Covers G (fun l => I (f l)) k := by
  intro c a
  obtain ⟨j, hj⟩ := hI c a
  obtain ⟨l, rfl⟩ := hf j
  exact ⟨l, hj⟩

/-- Every finite triangle-free graph of exact chromatic number k has a finite independent cover. -/
theorem exists_finite_independent_cover
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (Fintype.card V) → Set V,
      (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  refine ⟨fun j => G.neighborSet (e j), ?_, ?_⟩
  · intro j
    exact G.isIndepSet_neighborSet_of_triangleFree hG (e j)
  · exact covers_reindex G (fun v : V => G.neighborSet v)
      (full_neighborhood_cover G hchromatic) e e.surjective

/-- Candidate independent-cover cardinalities, with the palette retained as a parameter. -/
def coverSizes {V : Type u_next} (G : SimpleGraph V) (k : ℕ) : Set ℕ :=
  {m | ∃ I : Fin m → Set V, (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k}

/-- The least independent-cover cardinality; attainment requires a nonemptiness proof. -/
noncomputable def tau {V : Type u_next} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf (coverSizes G k)

/-- Nonemptiness prevents the empty-infimum convention from masquerading as a zero cover. -/
theorem coverSizes_nonempty
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    (coverSizes G k).Nonempty :=
  ⟨Fintype.card V, exists_finite_independent_cover G hG hchromatic⟩

/-- The independent-cover minimum is attained for a finite triangle-free exact-chromatic base. -/
theorem tau_attained
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (tau G k) → Set V,
      (∀ j, G.IsIndepSet (I j)) ∧ Covers G I k :=
  Nat.sInf_mem (coverSizes_nonempty G hG hchromatic)

/-- Every explicit independent cover is an upper bound for the attained minimum. -/
theorem tau_le_of_cover
    {V : Type u_next} (G : SimpleGraph V) {k m : ℕ}
    (I : Fin m → Set V) (hI : ∀ j, G.IsIndepSet (I j)) (hc : Covers G I k) :
    tau G k ≤ m :=
  Nat.sInf_le ⟨I, hI, hc⟩

/-- Full-neighborhood cloning gives the finite, non-asymptotic cover bound. -/
theorem tau_le_card
    {V : Type u_next} [Fintype V] (G : SimpleGraph V)
    (hG : G.CliqueFree 3) {k : ℕ}
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    tau G k ≤ Fintype.card V := by
  obtain ⟨I, hI, hc⟩ := exists_finite_independent_cover G hG hchromatic
  exact tau_le_of_cover G I hI hc

end MathFleetColorCover


namespace MathFleetColorCover

universe u_transport v_transport w_transport

/-- Transport an actual cover along a graph isomorphism, with no minimum convention involved. -/
theorem covers_iso
    {V : Type u_transport} {W : Type v_transport} {J : Type w_transport}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : J → Set V) {k : ℕ} (hc : Covers G I k) :
    Covers H (fun j => {x : W | e.symm x ∈ I j}) k := by
  intro c a
  let c' : G.Coloring (Fin k) := c.comp e.toHom
  obtain ⟨j, hj⟩ := hc c' a
  refine ⟨j, ?_⟩
  intro b hb
  obtain ⟨x, hx, hcx⟩ := hj b hb
  refine ⟨e x, ?_, ?_⟩
  · simpa only [Set.mem_setOf_eq, RelIso.symm_apply_apply] using hx
  · exact hcx

/-- Graph isomorphisms transport the independence requirement of a cover. -/
theorem independent_cover_iso
    {V : Type u_transport} {W : Type v_transport} {J : Type w_transport}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : J → Set V) (hI : ∀ j, G.IsIndepSet (I j)) :
    ∀ j, H.IsIndepSet {x : W | e.symm x ∈ I j} := by
  intro j x hx y hy _ hxy
  have hxy' : G.Adj (e.symm x) (e.symm y) := e.symm.toHom.map_adj hxy
  exact hI j hx hy (G.ne_of_adj hxy') hxy'

/-- An independent cover indexed by an arbitrary finite type bounds tau by its cardinality. -/
theorem tau_le_card_index
    {V : Type u_transport} {J : Type v_transport} [Fintype J]
    (G : SimpleGraph V) (I : J → Set V) {k : ℕ}
    (hI : ∀ j, G.IsIndepSet (I j)) (hc : Covers G I k) :
    tau G k ≤ Fintype.card J := by
  classical
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  exact tau_le_of_cover G (fun j => I (e j)) (fun j => hI (e j))
    (covers_reindex G I hc e e.surjective)

/-- The canonical reverse decomposition supplies an independent family when the whole graph
is triangle-free. -/
theorem independent_neighborhoodsAt
    {V : Type u_transport} (G : SimpleGraph V) (a : V)
    (htriangle : G.CliqueFree 3) :
    ∀ j, (baseAt G a).IsIndepSet (neighborhoodsAt G a j) := by
  have hN := G.isIndepSet_neighborSet_of_triangleFree htriangle a
  have hext : (extension (baseAt G a) (neighborhoodsAt G a)).CliqueFree 3 :=
    SimpleGraph.CliqueFree.comap (decompositionIso G a hN).isContained htriangle
  exact ((cliqueFree_three_iff (baseAt G a) (neighborhoodsAt G a)).mp hext).2

/-- Every non-k-colorable triangle-free graph bounds the cover cost of each canonical base. -/
theorem tau_base_le_card
    {V : Type u_transport} (G : SimpleGraph V) (a : V)
    [Fintype (CloneAt G a)] {k : ℕ}
    (htriangle : G.CliqueFree 3) (hnot : ¬ G.Colorable k) :
    tau (baseAt G a) k ≤ Fintype.card (CloneAt G a) := by
  have hN := G.isIndepSet_neighborSet_of_triangleFree htriangle a
  exact tau_le_card_index (baseAt G a) (neighborhoodsAt G a)
    (independent_neighborhoodsAt G a htriangle)
    ((not_colorable_at_iff G a hN k).mp hnot)

/-- An attained independent cover constructs the next chromatic number and its exact order. -/
theorem attained_cover_extension
    {V : Type u_transport} [Fintype V] (G : SimpleGraph V)
    (htriangle : G.CliqueFree 3) {k : ℕ} (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    ∃ I : Fin (tau G k) → Set V,
      (extension G I).CliqueFree 3 ∧
      (extension G I).chromaticNumber = (k : ℕ∞) + 1 ∧
      Fintype.card (V ⊕ Option (Fin (tau G k))) = Fintype.card V + tau G k + 1 := by
  obtain ⟨I, hI, hc⟩ := tau_attained G htriangle hchromatic
  refine ⟨I, cliqueFree_three G I htriangle hI, ?_, ?_⟩
  · exact (chromaticNumber_eq_succ_iff G I hk
      (SimpleGraph.chromaticNumber_le_iff_colorable.mp hchromatic.le)).mpr hc
  · simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Nat.add_assoc]

/-- Reindex the constructed extension and insert it into the literal finite order minimum. -/
theorem minimum_order_le_card_add_tau
    {V : Type u_transport} [Fintype V] (G : SimpleGraph V)
    (htriangle : G.CliqueFree 3) {k : ℕ} (hk : 0 < k)
    (hchromatic : G.chromaticNumber = (k : ℕ∞)) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = (k : ℕ∞) + 1} ≤ Fintype.card V + tau G k + 1 := by
  classical
  obtain ⟨I, hItriangle, hIchromatic, hIcard⟩ :=
    attained_cover_extension G htriangle hk hchromatic
  let E := extension G I
  let n := Fintype.card V + tau G k + 1
  let H : SimpleGraph (Fin n) := E.overFin (n := n) hIcard
  let e : E ≃g H := E.overFinIso (n := n) hIcard
  apply Nat.sInf_le
  refine ⟨H, SimpleGraph.CliqueFree.comap e.symm.isContained hItriangle, ?_⟩
  exact (SimpleGraph.chromaticNumber_congr e).symm.trans hIchromatic

end MathFleetColorCover


namespace MathFleetColorCover

universe u_rec

/-- Orders of bases plus their own independent-cover costs at the specified palette size. -/
def baseCosts (r : ℕ) : Set ℕ :=
  {m | ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
    F.CliqueFree 3 ∧ F.chromaticNumber = (r : ℕ∞) ∧ m = n + tau F r}

/-- Every positive chromatic number occurs in a finite triangle-free graph on a standard
finite vertex type. -/
theorem exact_orders_nonempty (d : ℕ) :
    ({n : ℕ | ∃ F : SimpleGraph (Fin n),
      F.CliqueFree 3 ∧ F.chromaticNumber = ((d + 1 : ℕ) : ℕ∞)} : Set ℕ).Nonempty := by
  classical
  induction d with
  | zero =>
    refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by decide), ?_⟩
    simpa using (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  | succ d ih =>
    obtain ⟨n, F, htri, hχ⟩ := ih
    let I (v : Fin n) := F.neighborSet v
    let E := extension F I
    have hEtri : E.CliqueFree 3 :=
      cliqueFree_three F I htri (fun v => F.isIndepSet_neighborSet_of_triangleFree htri v)
    have hEχ : E.chromaticNumber = ((d + 1 : ℕ) : ℕ∞) + 1 :=
      full_neighborhood_extension F (Nat.succ_pos d) hχ
    let m := Fintype.card (Fin n ⊕ Option (Fin n))
    let H : SimpleGraph (Fin m) := E.overFin (n := m) rfl
    let e : E ≃g H := E.overFinIso (n := m) rfl
    refine ⟨m, H, SimpleGraph.CliqueFree.comap e.symm.isContained hEtri, ?_⟩
    simpa only [Nat.succ_eq_add_one, Nat.cast_add_one] using
      (SimpleGraph.chromaticNumber_congr e).symm.trans hEχ

/-- In every positive palette size, some finite base contributes its order and cover cost. -/
theorem baseCosts_nonempty (d : ℕ) : (baseCosts (d + 1)).Nonempty := by
  obtain ⟨n, F, htri, hχ⟩ := exact_orders_nonempty d
  exact ⟨n + tau F (d + 1), n, F, htri, hχ, rfl⟩

/-- The triangle-free property passes to the base outside the closed neighborhood. -/
theorem baseAt_cliqueFree_three {X : Type u_rec} (G : SimpleGraph X)
    (a : X) (htri : G.CliqueFree 3) : (baseAt G a).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact htri {x.val, y.val, z.val}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- Relabel any finite exact-chromatic base onto a standard vertex type and transport an
actual optimal cover. Its order and cover cost bound the cost minimum. -/
theorem baseCost_min_le_card_add_tau {X : Type u_rec} [Fintype X]
    (G : SimpleGraph X) (htri : G.CliqueFree 3) {r : ℕ}
    (hχ : G.chromaticNumber = (r : ℕ∞)) :
    sInf (baseCosts r) ≤ Fintype.card X + tau G r := by
  classical
  let n := Fintype.card X
  let H : SimpleGraph (Fin n) := G.overFin (n := n) rfl
  let e : G ≃g H := G.overFinIso (n := n) rfl
  have hHtri : H.CliqueFree 3 := SimpleGraph.CliqueFree.comap e.symm.isContained htri
  have hHχ : H.chromaticNumber = (r : ℕ∞) :=
    (SimpleGraph.chromaticNumber_congr e).symm.trans hχ
  obtain ⟨I, hI, hc⟩ := tau_attained G htri hχ
  have htau : tau H r ≤ tau G r :=
    tau_le_of_cover H (fun j => {y : Fin n | e.symm y ∈ I j})
      (independent_cover_iso e I hI) (covers_iso e I hc)
  have hcost : n + tau H r ∈ baseCosts r := ⟨n, H, hHtri, hHχ, rfl⟩
  exact (Nat.sInf_le hcost).trans (Nat.add_le_add_left htau n)

/-- Extending an optimal base gives the forward inequality for the two literal minima. -/
theorem order_min_le_one_add_baseCost_min (k : ℕ) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} ≤ 1 + sInf (baseCosts (k + 1)) := by
  obtain ⟨n, F, htri, hχ, hcost⟩ := Nat.sInf_mem (baseCosts_nonempty k)
  have h := minimum_order_le_card_add_tau F htri (Nat.succ_pos k) hχ
  rw [Fintype.card_fin] at h
  calc
    _ ≤ n + tau F (k + 1) + 1 := h
    _ = 1 + sInf (baseCosts (k + 1)) := by rw [hcost, Nat.add_comm 1]

/-- Decompose a graph attaining the order minimum at any of its vertices. -/
theorem one_add_baseCost_min_le_order_min (k : ℕ) (hk : 0 < k) :
    1 + sInf (baseCosts (k + 1)) ≤
      sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
        H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} := by
  classical
  let orders : Set ℕ := {n | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
    H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1}
  let M := sInf orders
  have hnonempty : orders.Nonempty := by
    obtain ⟨n, H, hT, hχ⟩ := exact_orders_nonempty (k + 1)
    refine ⟨n, H, hT, ?_⟩
    simpa only [Nat.cast_add_one] using hχ
  obtain ⟨G, htri, hχ⟩ : ∃ G : SimpleGraph (Fin M), G.CliqueFree 3 ∧
      G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1 := Nat.sInf_mem hnonempty
  have hcount : (k + 1) + 1 ≤ M := by
    have h := G.colorable_of_fintype.chromaticNumber_le
    rw [hχ, Fintype.card_fin, ← Nat.cast_add_one, Nat.cast_le] at h
    exact h
  let a : Fin M := ⟨0, by omega⟩
  letI : Fintype (OriginalAt G a) := Fintype.ofFinite _
  letI : Fintype (CloneAt G a) := Fintype.ofFinite _
  have hncol : ¬ G.Colorable (k + 1) :=
    (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp hχ).2
  have horder : Fintype.card (Fin M) = sInf orders := Fintype.card_fin M
  have hbaseχ : (baseAt G a).chromaticNumber = ((k + 1 : ℕ) : ℕ∞) := by
    simpa only [Nat.cast_add_one] using
      base_chromaticNumber_eq_of_literal_minimum G a hk htri hncol horder
  have hcost := baseCost_min_le_card_add_tau (baseAt G a) (baseAt_cliqueFree_three G a htri) hbaseχ
  have htau := tau_base_le_card G a htri hncol
  have hsplit := card_decomposition G a
  rw [Fintype.card_fin] at hsplit
  change 1 + sInf (baseCosts (k + 1)) ≤ M
  omega

/-- At every base chromatic number at least two, the next minimum order equals one plus
the minimum, over the same triangle-free bases, of base order plus independent-cover cost. -/
theorem minimum_cover_recurrence (k : ℕ) (hk : 0 < k) :
    sInf {n : ℕ | ∃ H : SimpleGraph (Fin n), H.CliqueFree 3 ∧
      H.chromaticNumber = ((k + 1 : ℕ) : ℕ∞) + 1} = 1 + sInf (baseCosts (k + 1)) :=
  le_antisymm (order_min_le_one_add_baseCost_min k) (one_add_baseCost_min_le_order_min k hk)

end MathFleetColorCover


namespace MathFleetColorCoverAudit

universe u_guard v_guard w_guard

theorem coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∃ c : G.Coloring α, ∃ a : α, ∀ j : J, ∃ b : α,
        b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.coloring_exists_iff G I α

theorem not_coloring_exists_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (α : Type w_guard) :
    ¬ _root_.Nonempty ((_root_.MathFleetColorCover.extension G I).Coloring α) ↔
      ∀ c : G.Coloring α, ∀ a : α, ∃ j : J, ∀ b : α,
        b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_coloring_exists_iff G I α

theorem colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∃ c : G.Coloring (_root_.Fin k), ∃ a : _root_.Fin k,
        ∀ j : J, ∃ b : _root_.Fin k,
          b ≠ a ∧ ∀ v : V, v ∈ I j → c v ≠ b :=
  _root_.MathFleetColorCover.colorable_iff G I k

theorem not_colorable_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) (k : _root_.Nat) :
    ¬ (_root_.MathFleetColorCover.extension G I).Colorable k ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.not_colorable_iff G I k

theorem colorable_succ
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).Colorable (k + 1) :=
  _root_.MathFleetColorCover.colorable_succ G I hk hc

theorem chromaticNumber_eq_succ_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    {k : _root_.Nat} (hk : 0 < k) (hc : G.Colorable k) :
    (_root_.MathFleetColorCover.extension G I).chromaticNumber = (k : ℕ∞) + 1 ↔
      ∀ c : G.Coloring (_root_.Fin k), ∀ a : _root_.Fin k,
        ∃ j : J, ∀ b : _root_.Fin k,
          b ≠ a → ∃ v : V, v ∈ I j ∧ c v = b :=
  _root_.MathFleetColorCover.chromaticNumber_eq_succ_iff G I hk hc

theorem cliqueFree_three
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V)
    (hG : G.CliqueFree 3) (hI : ∀ j : J, G.IsIndepSet (I j)) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 :=
  _root_.MathFleetColorCover.cliqueFree_three G I hG hI

theorem cliqueFree_three_iff
    {V : Type u_guard} {J : Type v_guard}
    (G : _root_.SimpleGraph V) (I : J → _root_.Set V) :
    (_root_.MathFleetColorCover.extension G I).CliqueFree 3 ↔
      G.CliqueFree 3 ∧ ∀ j : J, G.IsIndepSet (I j) :=
  _root_.MathFleetColorCover.cliqueFree_three_iff G I

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_reverse_guard

theorem decomposition_iso
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) :
    _root_.Nonempty (
      _root_.SimpleGraph.Iso
        (_root_.MathFleetColorCover.extension
          (_root_.MathFleetColorCover.baseAt G a)
          (_root_.MathFleetColorCover.neighborhoodsAt G a)) G) :=
  _root_.MathFleetColorCover.decomposition_iso G a hN

theorem colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    G.Colorable k ↔
      ∃ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∃ b : _root_.Fin k,
          ∀ j : _root_.MathFleetColorCover.CloneAt G a, ∃ d : _root_.Fin k,
            d ≠ b ∧ ∀ x : _root_.MathFleetColorCover.OriginalAt G a,
              x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j → c x ≠ d :=
  _root_.MathFleetColorCover.colorable_at_iff G a hN k

theorem not_colorable_at_iff
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a)) (k : _root_.Nat) :
    ¬ G.Colorable k ↔
      ∀ c : (_root_.MathFleetColorCover.baseAt G a).Coloring (_root_.Fin k),
        ∀ b : _root_.Fin k,
          ∃ j : _root_.MathFleetColorCover.CloneAt G a,
            ∀ d : _root_.Fin k, d ≠ b →
              ∃ x : _root_.MathFleetColorCover.OriginalAt G a,
                x ∈ _root_.MathFleetColorCover.neighborhoodsAt G a j ∧ c x = d :=
  _root_.MathFleetColorCover.not_colorable_at_iff G a hN k

theorem card_decomposition
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    [_root_.Fintype (_root_.MathFleetColorCover.OriginalAt G a)]
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt G a)] :
    _root_.Fintype.card V =
      _root_.Fintype.card (_root_.MathFleetColorCover.OriginalAt G a) +
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt G a) + 1 :=
  _root_.MathFleetColorCover.card_decomposition G a

theorem base_chromaticNumber_eq_of_vertex_critical
    {V : Type u_reverse_guard}
    (G : _root_.SimpleGraph V) (a : V)
    (hN : G.IsIndepSet (G.neighborSet a))
    {k : _root_.Nat} (hk : 0 < k)
    (hG : ¬ G.Colorable (k + 1))
    (hdelete : (G.induce {x : V | x ≠ a}).Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_vertex_critical
    G a hN hk hG hdelete

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_minimal_guard

theorem deletion_colorable_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    (k : _root_.Nat)
    (htriangle : G.CliqueFree 3)
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable k) :
    (G.induce {x : V | x ≠ a}).Colorable k :=
  _root_.MathFleetColorCover.deletion_colorable_of_order_minimality
    G a k htriangle hsmall

theorem base_chromaticNumber_eq_of_order_minimality
    {V : Type u_minimal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hsmall :
      ∀ n : _root_.Nat, n < _root_.Fintype.card V →
        ∀ H : _root_.SimpleGraph (_root_.Fin n),
          H.CliqueFree 3 → H.Colorable (k + 1)) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_order_minimality
    G a hk htriangle hnot hsmall

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_exact_guard

theorem exists_exact_successor_subgraph
    {n : _root_.Nat}
    (G : _root_.SimpleGraph (_root_.Fin n))
    (k : _root_.Nat) (hk : 1 ≤ k)
    (hnot : ¬ G.Colorable k) :
    ∃ H : _root_.SimpleGraph (_root_.Fin n),
      H ≤ G ∧ H.chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.exists_exact_successor_subgraph G k hk hnot

theorem smaller_colorable_of_exact_order_bound
    (k M : _root_.Nat) (hk : 1 ≤ k)
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = (k : ℕ∞) + 1 → M ≤ n) :
    ∀ n : _root_.Nat, n < M →
      ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 → H.Colorable k :=
  _root_.MathFleetColorCover.smaller_colorable_of_exact_order_bound
    k M hk hbound

theorem base_chromaticNumber_eq_of_exact_order_minimality
    {V : Type u_exact_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (hbound :
      ∀ n : _root_.Nat, ∀ H : _root_.SimpleGraph (_root_.Fin n),
        H.CliqueFree 3 →
          H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1 →
            _root_.Fintype.card V ≤ n) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_exact_order_minimality
    G a hk htriangle hnot hbound

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_literal_guard

theorem base_chromaticNumber_eq_of_literal_minimum
    {V : Type u_literal_guard}
    (G : _root_.SimpleGraph V) (a : V)
    [_root_.Fintype V]
    {k : _root_.Nat} (hk : 0 < k)
    (htriangle : G.CliqueFree 3)
    (hnot : ¬ G.Colorable (k + 1))
    (horder :
      _root_.Fintype.card V =
        _root_.InfSet.sInf {n : _root_.Nat |
          ∃ H : _root_.SimpleGraph (_root_.Fin n),
            H.CliqueFree 3 ∧
              H.chromaticNumber = ((k + 1 : _root_.Nat) : ℕ∞) + 1}) :
    (_root_.MathFleetColorCover.baseAt G a).chromaticNumber = (k : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.base_chromaticNumber_eq_of_literal_minimum
    G a hk htriangle hnot horder

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_ng v_ng w_ng

-- Fix the meanings of the three new definitions used in the theorem statements.
example {X : Type u_ng} {A : Type v_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.Covers F S q ↔
      ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
        ∃ a : A, ∀ d : _root_.Fin q, d ≠ omitted →
          ∃ x : X, x ∈ S a ∧ paint x = d := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q m : _root_.Nat) :
    m ∈ _root_.MathFleetColorCover.coverSizes F q ↔
      ∃ S : _root_.Fin m → _root_.Set X,
        (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q := Iff.rfl

example {X : Type u_ng} (F : _root_.SimpleGraph X) (q : _root_.Nat) :
    _root_.MathFleetColorCover.tau F q =
      _root_.InfSet.sInf (_root_.MathFleetColorCover.coverSizes F q) := rfl

theorem full_neighborhood_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∀ paint : F.Coloring (_root_.Fin q), ∀ omitted : _root_.Fin q,
      ∃ v : X, ∀ d : _root_.Fin q, d ≠ omitted →
        ∃ x : X, x ∈ F.neighborSet v ∧ paint x = d :=
  _root_.MathFleetColorCover.full_neighborhood_cover F hχ

theorem full_neighborhood_extension
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q : _root_.Nat}
    (hq : 0 < q) (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.extension F (fun v : X => F.neighborSet v)).chromaticNumber =
      (q : ℕ∞) + 1 :=
  _root_.MathFleetColorCover.full_neighborhood_extension F hq hχ

theorem covers_reindex
    {X : Type u_ng} {A : Type v_ng} {B : Type w_ng} (F : _root_.SimpleGraph X)
    (S : A → _root_.Set X) {q : _root_.Nat} (hS : _root_.MathFleetColorCover.Covers F S q)
    (p : B → A) (hp : _root_.Function.Surjective p) :
    _root_.MathFleetColorCover.Covers F (fun b : B => S (p b)) q :=
  _root_.MathFleetColorCover.covers_reindex F S hS p hp

theorem exists_finite_independent_cover
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.Fintype.card X) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.exists_finite_independent_cover F htri hχ

theorem coverSizes_nonempty
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    (_root_.MathFleetColorCover.coverSizes F q).Nonempty :=
  _root_.MathFleetColorCover.coverSizes_nonempty F htri hχ

theorem tau_attained
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.MathFleetColorCover.tau F q) → _root_.Set X,
      (∀ j, F.IsIndepSet (S j)) ∧ _root_.MathFleetColorCover.Covers F S q :=
  _root_.MathFleetColorCover.tau_attained F htri hχ

theorem tau_le_of_cover
    {X : Type u_ng} (F : _root_.SimpleGraph X) {q m : _root_.Nat}
    (S : _root_.Fin m → _root_.Set X) (hstab : ∀ j, F.IsIndepSet (S j))
    (hcovers : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.tau F q ≤ m :=
  _root_.MathFleetColorCover.tau_le_of_cover F S hstab hcovers

theorem tau_le_card
    {X : Type u_ng} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hχ : F.chromaticNumber = (q : ℕ∞)) :
    _root_.MathFleetColorCover.tau F q ≤ _root_.Fintype.card X :=
  _root_.MathFleetColorCover.tau_le_card F htri hχ

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_tg v_tg w_tg

theorem covers_iso
    {X : Type u_tg} {Y : Type v_tg} {A : Type w_tg}
    {F : _root_.SimpleGraph X} {K : _root_.SimpleGraph Y}
    (iso : _root_.SimpleGraph.Iso F K) (S : A → _root_.Set X) {q : _root_.Nat}
    (hS : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.Covers K (fun j => {y : Y | iso.symm y ∈ S j}) q :=
  _root_.MathFleetColorCover.covers_iso iso S hS

theorem independent_cover_iso
    {X : Type u_tg} {Y : Type v_tg} {A : Type w_tg}
    {F : _root_.SimpleGraph X} {K : _root_.SimpleGraph Y}
    (iso : _root_.SimpleGraph.Iso F K) (S : A → _root_.Set X)
    (hS : ∀ j, F.IsIndepSet (S j)) :
    ∀ j, K.IsIndepSet {y : Y | iso.symm y ∈ S j} :=
  _root_.MathFleetColorCover.independent_cover_iso iso S hS

theorem tau_le_card_index
    {X : Type u_tg} {A : Type v_tg} [_root_.Fintype A]
    (F : _root_.SimpleGraph X) (S : A → _root_.Set X) {q : _root_.Nat}
    (hstab : ∀ j, F.IsIndepSet (S j)) (hcovers : _root_.MathFleetColorCover.Covers F S q) :
    _root_.MathFleetColorCover.tau F q ≤ _root_.Fintype.card A :=
  _root_.MathFleetColorCover.tau_le_card_index F S hstab hcovers

theorem independent_neighborhoodsAt
    {X : Type u_tg} (F : _root_.SimpleGraph X) (v : X) (htri : F.CliqueFree 3) :
    ∀ j : _root_.MathFleetColorCover.CloneAt F v,
      (_root_.MathFleetColorCover.baseAt F v).IsIndepSet
        (_root_.MathFleetColorCover.neighborhoodsAt F v j) :=
  _root_.MathFleetColorCover.independent_neighborhoodsAt F v htri

theorem tau_base_le_card
    {X : Type u_tg} (F : _root_.SimpleGraph X) (v : X)
    [_root_.Fintype (_root_.MathFleetColorCover.CloneAt F v)] {q : _root_.Nat}
    (htri : F.CliqueFree 3) (hnc : ¬ F.Colorable q) :
    _root_.MathFleetColorCover.tau (_root_.MathFleetColorCover.baseAt F v) q ≤
      _root_.Fintype.card (_root_.MathFleetColorCover.CloneAt F v) :=
  _root_.MathFleetColorCover.tau_base_le_card F v htri hnc

theorem attained_cover_extension
    {X : Type u_tg} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hq : 0 < q)
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    ∃ S : _root_.Fin (_root_.MathFleetColorCover.tau F q) → _root_.Set X,
      (_root_.MathFleetColorCover.extension F S).CliqueFree 3 ∧
      (_root_.MathFleetColorCover.extension F S).chromaticNumber = (q : ℕ∞) + 1 ∧
      _root_.Fintype.card (_root_.Sum X (_root_.Option (_root_.Fin
        (_root_.MathFleetColorCover.tau F q)))) =
        _root_.Fintype.card X + _root_.MathFleetColorCover.tau F q + 1 :=
  _root_.MathFleetColorCover.attained_cover_extension F htri hq hχ

theorem minimum_order_le_card_add_tau
    {X : Type u_tg} [_root_.Fintype X] (F : _root_.SimpleGraph X)
    (htri : F.CliqueFree 3) {q : _root_.Nat} (hq : 0 < q)
    (hχ : F.chromaticNumber = (q : ℕ∞)) :
    _root_.InfSet.sInf {m : _root_.Nat | ∃ K : _root_.SimpleGraph (_root_.Fin m),
      K.CliqueFree 3 ∧ K.chromaticNumber = (q : ℕ∞) + 1} ≤
      _root_.Fintype.card X + _root_.MathFleetColorCover.tau F q + 1 :=
  _root_.MathFleetColorCover.minimum_order_le_card_add_tau F htri hq hχ

end MathFleetColorCoverAudit


namespace MathFleetColorCoverAudit

universe u_rg

example (q c : _root_.Nat) :
    c ∈ _root_.MathFleetColorCover.baseCosts q ↔
      ∃ t : _root_.Nat, ∃ B : _root_.SimpleGraph (_root_.Fin t),
        B.CliqueFree 3 ∧ B.chromaticNumber = (q : ℕ∞) ∧
          c = t + _root_.MathFleetColorCover.tau B q := Iff.rfl

theorem exact_orders_nonempty (j : _root_.Nat) :
    ({t : _root_.Nat | ∃ B : _root_.SimpleGraph (_root_.Fin t),
      B.CliqueFree 3 ∧ B.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞)} :
      _root_.Set _root_.Nat).Nonempty :=
  _root_.MathFleetColorCover.exact_orders_nonempty j

theorem baseCosts_nonempty (j : _root_.Nat) :
    (_root_.MathFleetColorCover.baseCosts (j + 1)).Nonempty :=
  _root_.MathFleetColorCover.baseCosts_nonempty j

theorem baseAt_cliqueFree_three {Y : Type u_rg} (H : _root_.SimpleGraph Y) (v : Y)
    (hH : H.CliqueFree 3) : (_root_.MathFleetColorCover.baseAt H v).CliqueFree 3 :=
  _root_.MathFleetColorCover.baseAt_cliqueFree_three H v hH

theorem baseCost_min_le_card_add_tau {Y : Type u_rg} [_root_.Fintype Y]
    (B : _root_.SimpleGraph Y) (hB : B.CliqueFree 3) {q : _root_.Nat}
    (hexact : B.chromaticNumber = (q : ℕ∞)) :
    _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts q) ≤
      _root_.Fintype.card Y + _root_.MathFleetColorCover.tau B q :=
  _root_.MathFleetColorCover.baseCost_min_le_card_add_tau B hB hexact

theorem order_min_le_one_add_baseCost_min (j : _root_.Nat) :
    _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
      H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} ≤
      1 + _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts (j + 1)) :=
  _root_.MathFleetColorCover.order_min_le_one_add_baseCost_min j

theorem one_add_baseCost_min_le_order_min (j : _root_.Nat) (hj : 0 < j) :
    1 + _root_.InfSet.sInf (_root_.MathFleetColorCover.baseCosts (j + 1)) ≤
      _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
        H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} :=
  _root_.MathFleetColorCover.one_add_baseCost_min_le_order_min j hj

-- Both minima, orders and chromatic numbers are written explicitly in this final guard.
theorem minimum_cover_recurrence (j : _root_.Nat) (hj : 0 < j) :
    _root_.InfSet.sInf {t : _root_.Nat | ∃ H : _root_.SimpleGraph (_root_.Fin t),
      H.CliqueFree 3 ∧ H.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) + 1} =
      1 + _root_.InfSet.sInf {c : _root_.Nat |
        ∃ t : _root_.Nat, ∃ B : _root_.SimpleGraph (_root_.Fin t),
          B.CliqueFree 3 ∧ B.chromaticNumber = ((j + 1 : _root_.Nat) : ℕ∞) ∧
            c = t + _root_.MathFleetColorCover.tau B (j + 1)} :=
  _root_.MathFleetColorCover.minimum_cover_recurrence j hj

end MathFleetColorCoverAudit


#print axioms _root_.MathFleetColorCover.full_neighborhood_cover
#print axioms _root_.MathFleetColorCoverAudit.full_neighborhood_cover
#print axioms _root_.MathFleetColorCover.full_neighborhood_extension
#print axioms _root_.MathFleetColorCoverAudit.full_neighborhood_extension
#print axioms _root_.MathFleetColorCover.covers_reindex
#print axioms _root_.MathFleetColorCoverAudit.covers_reindex
#print axioms _root_.MathFleetColorCover.exists_finite_independent_cover
#print axioms _root_.MathFleetColorCoverAudit.exists_finite_independent_cover
#print axioms _root_.MathFleetColorCover.coverSizes_nonempty
#print axioms _root_.MathFleetColorCoverAudit.coverSizes_nonempty
#print axioms _root_.MathFleetColorCover.tau_attained
#print axioms _root_.MathFleetColorCoverAudit.tau_attained
#print axioms _root_.MathFleetColorCover.tau_le_of_cover
#print axioms _root_.MathFleetColorCoverAudit.tau_le_of_cover
#print axioms _root_.MathFleetColorCover.tau_le_card
#print axioms _root_.MathFleetColorCoverAudit.tau_le_card
#print axioms _root_.MathFleetColorCover.covers_iso
#print axioms _root_.MathFleetColorCoverAudit.covers_iso
#print axioms _root_.MathFleetColorCover.independent_cover_iso
#print axioms _root_.MathFleetColorCoverAudit.independent_cover_iso
#print axioms _root_.MathFleetColorCover.tau_le_card_index
#print axioms _root_.MathFleetColorCoverAudit.tau_le_card_index
#print axioms _root_.MathFleetColorCover.independent_neighborhoodsAt
#print axioms _root_.MathFleetColorCoverAudit.independent_neighborhoodsAt
#print axioms _root_.MathFleetColorCover.tau_base_le_card
#print axioms _root_.MathFleetColorCoverAudit.tau_base_le_card
#print axioms _root_.MathFleetColorCover.attained_cover_extension
#print axioms _root_.MathFleetColorCoverAudit.attained_cover_extension
#print axioms _root_.MathFleetColorCover.minimum_order_le_card_add_tau
#print axioms _root_.MathFleetColorCoverAudit.minimum_order_le_card_add_tau
#print axioms _root_.MathFleetColorCover.exact_orders_nonempty
#print axioms _root_.MathFleetColorCoverAudit.exact_orders_nonempty
#print axioms _root_.MathFleetColorCover.baseCosts_nonempty
#print axioms _root_.MathFleetColorCoverAudit.baseCosts_nonempty
#print axioms _root_.MathFleetColorCover.baseAt_cliqueFree_three
#print axioms _root_.MathFleetColorCoverAudit.baseAt_cliqueFree_three
#print axioms _root_.MathFleetColorCover.baseCost_min_le_card_add_tau
#print axioms _root_.MathFleetColorCoverAudit.baseCost_min_le_card_add_tau
#print axioms _root_.MathFleetColorCover.order_min_le_one_add_baseCost_min
#print axioms _root_.MathFleetColorCoverAudit.order_min_le_one_add_baseCost_min
#print axioms _root_.MathFleetColorCover.one_add_baseCost_min_le_order_min
#print axioms _root_.MathFleetColorCoverAudit.one_add_baseCost_min_le_order_min
#print axioms _root_.MathFleetColorCover.minimum_cover_recurrence
#print axioms _root_.MathFleetColorCoverAudit.minimum_cover_recurrence
