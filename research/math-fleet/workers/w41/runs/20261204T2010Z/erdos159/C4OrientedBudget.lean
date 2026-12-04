import Mathlib

/-!
# Exact capacity after excluding both orientations of an edge

For an actual finite simple graph, every undirected edge has precisely two
darts. If the darts in a loss family avoid a specified family `F` of actual
edges, the two orientations of each edge in `F` are disjoint from all losses.
The resulting weighted budget uses the graph's genuine unordered edge count.
No C4-freeness, private-neighbor hypothesis, or desired cardinal inequality
is assumed here. Applying this accounting to Erdős 159 requires the separate
exchange, injection, and exclusion arguments.
-/

namespace Erdos159Research

open SimpleGraph Finset

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- All actual graph darts whose underlying undirected edge belongs to `F`. -/
noncomputable def edgeOrientationFinset [Fintype V] [DecidableRel G.Adj]
    (F : Finset (Sym2 V)) : Finset G.Dart := by
  classical
  exact Finset.univ.filter (fun d : G.Dart => d.edge ∈ F)

@[simp] theorem mem_edgeOrientationFinset [Fintype V] [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} {d : G.Dart} :
    d ∈ edgeOrientationFinset G F ↔ d.edge ∈ F := by
  classical
  simp only [edgeOrientationFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Once `e` lies in `F`, its whole dart fiber is present in the orientation family. -/
theorem edgeOrientationFinset_fiber [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {F : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ F) :
    (edgeOrientationFinset G F).filter (fun d => d.edge = e) =
      Finset.univ.filter (fun d : G.Dart => d.edge = e) := by
  ext d
  simp only [Finset.mem_filter, mem_edgeOrientationFinset, Finset.mem_univ, true_and]
  constructor
  · exact And.right
  · intro hde
    exact ⟨hde.symm ▸ he, hde⟩

/-- Each actual undirected edge contributes exactly two distinct orientations. -/
theorem edgeOrientationFinset_card [Fintype V] [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) :
    (edgeOrientationFinset G F).card = 2 * F.card := by
  classical
  have hmaps : (edgeOrientationFinset G F : Set G.Dart).MapsTo
      (fun d => d.edge) F := by
    intro d hd
    exact (mem_edgeOrientationFinset G).mp hd
  calc
    (edgeOrientationFinset G F).card =
        ∑ e ∈ F, ((edgeOrientationFinset G F).filter (fun d => d.edge = e)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _e ∈ F, 2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [edgeOrientationFinset_fiber G he]
      exact G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp (hF he))
    _ = 2 * F.card := by simp [Nat.mul_comm]

/-- Loss darts cannot reuse either orientation of any excluded actual edge. -/
theorem excluded_edges_dart_budget [Fintype V] [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (D : Finset G.Dart)
    (havoid : ∀ d ∈ D, d.edge ∉ F) :
    2 * F.card + D.card ≤ 2 * G.edgeFinset.card := by
  classical
  have hdisjoint : Disjoint (edgeOrientationFinset G F) D := by
    apply Finset.disjoint_left.mpr
    intro d hFdart hD
    exact havoid d hD ((mem_edgeOrientationFinset G).mp hFdart)
  have hsub : edgeOrientationFinset G F ∪ D ⊆ (Finset.univ : Finset G.Dart) := by
    intro d _
    exact Finset.mem_univ d
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisjoint, edgeOrientationFinset_card G hF,
    Finset.card_univ, G.dart_card_eq_twice_card_edges] at hcard
  exact hcard

/-- The same exact graph budget for a finite family of ordered adjacent vertex pairs. -/
theorem excluded_edges_ordered_pair_budget [Fintype V] [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hF : F ⊆ G.edgeFinset) (P : Finset (V × V))
    (hP : ∀ p ∈ P, G.Adj p.1 p.2)
    (havoid : ∀ p ∈ P, s(p.1, p.2) ∉ F) :
    2 * F.card + P.card ≤ 2 * G.edgeFinset.card := by
  classical
  let toDart : P → G.Dart := fun p => ⟨p.1, hP p.1 p.2⟩
  let D : Finset G.Dart := Finset.univ.image toDart
  have hinjective : Function.Injective toDart := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg SimpleGraph.Dart.toProd hpq
  have hDcard : D.card = P.card := by
    rw [Finset.card_image_of_injective _ hinjective]
    simp
  have hDavoid : ∀ d ∈ D, d.edge ∉ F := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact havoid p.1 p.2
  have hbudget := excluded_edges_dart_budget G hF D hDavoid
  rwa [hDcard] at hbudget

end Erdos159Research
