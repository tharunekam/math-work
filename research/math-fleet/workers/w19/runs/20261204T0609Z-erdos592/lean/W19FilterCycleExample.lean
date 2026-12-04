/- SPDX-License-Identifier: Apache-2.0
Cyclic directions of iterated adjacency alone are compatible with a
triangle-free graph. Three countable rows realize the cyclic half-graphs.
-/
import W19FilterTriangles
namespace W19FilterCycleExample
open Filter W19FilterTriangles

inductive Side | a | b | c deriving DecidableEq
abbrev Vertex := Side × ℕ
def follows : Side → Side → Prop
  | .a,.b | .b,.c | .c,.a => True
  | _,_ => False
def earlier (x y : Vertex) : Prop := follows x.1 y.1 ∧ x.2 < y.2

def graph : SimpleGraph Vertex where
  Adj x y := earlier x y ∨ earlier y x
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => h.elim (fun h => lt_irrefl _ h.2) (fun h => lt_irrefl _ h.2)⟩

theorem triangleFree : graph.CliqueFree 3 := by
  intro s h
  obtain ⟨⟨leftSide,i⟩,⟨middleSide,j⟩,⟨rightSide,k⟩,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp h
  change (follows leftSide middleSide ∧ i < j) ∨ (follows middleSide leftSide ∧ j < i) at hab
  change (follows leftSide rightSide ∧ i < k) ∨ (follows rightSide leftSide ∧ k < i) at hac
  change (follows middleSide rightSide ∧ j < k) ∨ (follows rightSide middleSide ∧ k < j) at hbc
  cases leftSide <;> cases middleSide <;> cases rightSide <;> simp_all [follows] <;> omega

def row (s : Side) (U : Ultrafilter ℕ) : Ultrafilter Vertex := Ultrafilter.map (fun n => (s,n)) U

theorem along {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop) (source target : Side) (h : follows source target) :
    forward graph (row source U) (row target U) := by
  simp only [forward,row,Ultrafilter.coe_map,Filter.eventually_map]
  apply Filter.Eventually.of_forall
  intro n
  exact (Filter.Eventually.filter_mono hu (eventually_gt_atTop n)).mono (fun _ hm => Or.inl ⟨h,hm⟩)

theorem cycle : ∃ A B C : Ultrafilter Vertex,
    forward graph A B ∧ forward graph B C ∧ forward graph C A ∧
    ¬forward graph B A ∧ ¬forward graph C B ∧ ¬forward graph A C := by
  obtain ⟨U,hu⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  let A := row .a U
  let B := row .b U
  let C := row .c U
  have ab : forward graph A B := along hu _ _ trivial
  have bc : forward graph B C := along hu _ _ trivial
  have ca : forward graph C A := along hu _ _ trivial
  exact ⟨A,B,C,ab,bc,ca,(fun ba => forbids graph triangleFree B C A bc ba ca),
    (fun cb => forbids graph triangleFree C A B ca cb ab),
    (fun ac => forbids graph triangleFree A B C ab ac bc)⟩
end W19FilterCycleExample
