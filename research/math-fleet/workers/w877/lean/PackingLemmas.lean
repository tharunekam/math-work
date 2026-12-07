import PentagonCorona
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Copy

namespace PentagonCorona

/-- In a bipartite layer with strict Hall expansion on nonempty proper point sets,
an independent selection missing a point can match the all-lines selection only
by taking every line and no points. Further point deletions are allowed. -/
theorem unique_line_layer_after_point_deletion
    {Point Line : Type*} [DecidableEq Line]
    {allPoints chosenPoints : Finset Point} {allLines chosenLines : Finset Line}
    (neighbors : Finset Point → Finset Line)
    (strictHall : ∀ S : Finset Point, S ⊆ allPoints → S.Nonempty → S ≠ allPoints →
      S.card < (neighbors S).card)
    (pointsInLayer : chosenPoints ⊆ allPoints)
    (missingPoint : ∃ p ∈ allPoints, p ∉ chosenPoints)
    (linesInLayer : chosenLines ⊆ allLines)
    (neighborsInLayer : neighbors chosenPoints ⊆ allLines)
    (independent : Disjoint chosenLines (neighbors chosenPoints))
    (atLeastAllLines : allLines.card ≤ chosenPoints.card + chosenLines.card) :
    chosenPoints = ∅ ∧ chosenLines = allLines := by
  classical
  by_cases empty : chosenPoints = ∅
  · refine ⟨empty, Finset.eq_of_subset_of_card_le linesInLayer ?_⟩
    simpa [empty] using atLeastAllLines
  · exfalso
    have proper : chosenPoints ≠ allPoints := by
      obtain ⟨p, inAll, omitted⟩ := missingPoint
      intro equal
      apply omitted
      rw [equal]
      exact inAll
    have expands := strictHall chosenPoints pointsInLayer
      (Finset.nonempty_iff_ne_empty.mpr empty) proper
    have cover : chosenLines ∪ neighbors chosenPoints ⊆ allLines :=
      Finset.union_subset linesInLayer neighborsInLayer
    have capacity := Finset.card_le_card cover
    rw [Finset.card_union_of_disjoint independent] at capacity
    omega

end PentagonCorona

#print axioms PentagonCorona.unique_line_layer_after_point_deletion

namespace PentagonCorona

open SimpleGraph

/-- A vertex is outside the closed neighborhood of every vertex of the pentagon. -/
def outsidePentagon {V : Type*} (G : SimpleGraph V)
    (f : Copy (cycleGraph 5) G) (x : V) : Prop :=
  ∀ i, f i ≠ x ∧ ¬ G.Adj (f i) x

/-- Greedy closed-neighborhood deletion leaves exactly the vertices outside a
pairwise anticomplete family of pentagons, with no pentagon in that remainder. -/
theorem exists_anticomplete_pentagon_remainder {V : Type*} (G : SimpleGraph V)
    (S : Finset V) :
    ∃ P : List (Copy (cycleGraph 5) G), ∃ R : Finset V,
      P.Pairwise (fun f g => ∀ i, outsidePentagon G f (g i)) ∧
      (∀ f ∈ P, ∀ i, f i ∈ S) ∧
      (∀ x, x ∈ R ↔ x ∈ S ∧ ∀ f ∈ P, outsidePentagon G f x) ∧
      ¬ (cycleGraph 5).IsContained (G.induce (R : Set V)) := by
  classical
  by_cases hasCycle : (cycleGraph 5).IsContained (G.induce (S : Set V))
  · obtain ⟨g⟩ := hasCycle
    let f := (Copy.induce G (S : Set V)).comp g
    have located (i : Fin 5) : f i ∈ S := (g i).property
    let U := S.filter (outsidePentagon G f)
    have omitted : f 0 ∉ U := by
      intro hx
      exact ((Finset.mem_filter.mp hx).2 0).1 rfl
    have smaller : U.card < S.card := by
      apply Finset.card_lt_card
      refine lt_of_le_of_ne (Finset.filter_subset _ S) ?_
      intro same
      apply omitted
      exact same.symm ▸ located 0
    obtain ⟨P,R,pairwise,contained,remainder,free⟩ :=
      exists_anticomplete_pentagon_remainder G U
    refine ⟨f :: P, R, List.pairwise_cons.mpr ⟨?_, pairwise⟩, ?_, ?_, free⟩
    · intro w hw i
      exact (Finset.mem_filter.mp (contained w hw i)).2
    · intro w hw i
      rcases List.mem_cons.mp hw with equal | inTail
      · simpa only [equal] using located i
      · exact (Finset.mem_filter.mp (contained w inTail i)).1
    · intro x
      rw [remainder x]
      constructor
      · rintro ⟨hx, old⟩
        obtain ⟨inS, away⟩ := Finset.mem_filter.mp hx
        refine ⟨inS, ?_⟩
        intro w hw
        rcases List.mem_cons.mp hw with equal | inTail
        · simpa only [equal] using away
        · exact old w inTail
      · rintro ⟨inS, away⟩
        exact ⟨Finset.mem_filter.mpr ⟨inS, away f (by simp)⟩,
          fun w hw => away w (List.mem_cons_of_mem _ hw)⟩
  · exact ⟨[], S, .nil, by simp, by simp, hasCycle⟩
termination_by S.card
decreasing_by exact smaller

end PentagonCorona

#print axioms PentagonCorona.exists_anticomplete_pentagon_remainder

namespace PentagonCorona

open SimpleGraph

/-- If every marked pentagon intersects a member of a family of pentagons,
then the uncovered vertices are precisely the leaves. In particular this
applies to every inclusion-maximal vertex-disjoint pentagon packing. -/
theorem uncovered_iff_leaf {k : ℕ} (P : List (Copy (cycleGraph 5) (graph k)))
    (covers : ∀ b : Fin k, ∃ f ∈ P, ∃ i j : Fin 5, f i = markedPentagon b j)
    (x : Vertex k) : (∀ f ∈ P, ∀ i : Fin 5, f i ≠ x) ↔ x ∈ leafSet k := by
  change _ ↔ x.2 = true
  constructor
  · intro avoid
    cases tag : x.2 with
    | true => rfl
    | false =>
      obtain ⟨f, hf, i, j, hij⟩ := covers x.1.1
      obtain ⟨b, image⟩ := five_cycle_core f
      have hblock : (f i).1.1 = x.1.1 :=
        calc
          (f i).1.1 = (markedPentagon x.1.1 j).1.1 := congrArg (fun y : Vertex k => y.1.1) hij
          _ = x.1.1 := rfl
      have hb : (f i).1.1 = b := ((image (f i)).1 ⟨i, rfl⟩).1
      obtain ⟨l, hl⟩ := (image x).2 ⟨hblock.symm.trans hb, tag⟩
      exact (avoid f hf l hl).elim
  · intro leaf f _ i he
    obtain ⟨b, image⟩ := five_cycle_core f
    have core : (f i).2 = false := ((image (f i)).1 ⟨i, rfl⟩).2
    rw [he, leaf] at core
    contradiction

/-- If no further vertex-disjoint copy can be added to the packing, its
intrinsic remainder, defined without choosing any particular pentagons,
is the independent leaf set. -/
theorem maximal_packing_remainder_eq_leafSet {k : ℕ}
    (P : List (Copy (cycleGraph 5) (graph k)))
    (maximal : ∀ g : Copy (cycleGraph 5) (graph k),
      ¬ (∀ f ∈ P, ∀ i j : Fin 5, g i ≠ f j)) :
    {x : Vertex k | ∀ f ∈ P, ∀ i : Fin 5, f i ≠ x} = leafSet k := by
  classical
  have covers (b : Fin k) : ∃ f ∈ P, ∃ i j : Fin 5, f i = markedPentagon b j := by
    by_contra missing
    apply maximal (markedPentagon b)
    intro f hf i j he
    exact missing ⟨f, hf, j, i, he.symm⟩
  ext x
  exact uncovered_iff_leaf P covers x

end PentagonCorona

#print axioms PentagonCorona.uncovered_iff_leaf
#print axioms PentagonCorona.maximal_packing_remainder_eq_leafSet
